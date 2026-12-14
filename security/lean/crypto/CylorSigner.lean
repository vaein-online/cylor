/-
The host of the signer machine. It does the one effect that each output
names: a storage write, one XMSS call or the release of a signature. It
never chooses a position and never edits a branch.
-/
import Cylor.SigningKeys
import Cylor.Replies

namespace Cylor.Host

open Cylor.Crypto Cylor.Wire
open Allocator (Branch Request Call)

structure Loaded where
  generation : Nat
  publicKey : Bytes
  branch : Branch

/-- The storage contract for one root. Each operation is atomic.

`acquire` starts a new owner generation and returns the durable record.
From then on every earlier generation is fenced. It returns nothing when
the record cannot be trusted. A call that an earlier owner has already
entered still finishes, so stop that owner first.

`owns` tells whether a generation is still the owner.

`commit` replaces `expected` by `next` for the current owner only. A
different stored branch is `uncertain`, since an earlier write may have
landed. -/
structure Store where
  create : (publicKey : Bytes) → IO Bool
  acquire : IO (Option Loaded)
  owns : (generation : Nat) → IO Bool
  commit : (generation : Nat) → (expected next : Branch) → IO Ack

/-- Key generation. Store the returned bytes with `Store.create`. -/
def generate (hashes : Hashes IO) (p : Profile) (seed : Digest64) : IO (Option V3.Root) := do
  (← V3.Instance.derive hashes p seed).root hashes

/-- One owner generation. `machine` is empty while a request runs and
after any failure, so a failed session can never sign again. `slots` holds
the private checkpoints and trees of the active slots. They are rebuilt
from the seed on demand after a restart. -/
structure Session (p : Profile) where
  hashes : Hashes IO
  store : Store
  inst : V3.Instance p
  root : Digest64
  /-- The root descriptor in the stored public key. -/
  trusted : Descriptor
  machine : IO.Ref (Option Signer.Machine)
  slots : IO.Ref (List (V3.SlotKeys p))
  buildSlot : V3.Slot p → IO (V3.SlotKeys p)
  /-- Sees every input given to the machine. Tests replay them. -/
  tap : Signer.Input → IO Unit

/-- All that one call needs besides the XMSS primitive. -/
structure Ready (p : Profile) where
  call : Call
  keys : V3.SlotKeys p
  framed : V3.Framed

namespace Session

variable {p : Profile}

/-- Take ownership and load the branch. The stored key must carry this
profile and this seed's instance identifier. Ownership is taken first, so
an open that fails this check has still fenced the previous owner. -/
def «open» (hashes : Hashes IO) (store : Store) (p : Profile) (seed : Digest64)
    (tap : Signer.Input → IO Unit := fun _ => pure ()) : IO (Except Reply (Session p)) := do
  let some loaded ← store.acquire | return .error .storageError
  let inst ← V3.Instance.derive hashes p seed
  let some key := TrustedKey.decode loaded.publicKey
    | return .error (.failed "stored public key")
  unless key.profile == p && key.body.instanceId == ofArray inst.id.val do
    return .error (.failed "stored key belongs to another seed or profile")
  return .ok {
    hashes, store, inst, tap
    root := ← V3.rootId hashes loaded.publicKey
    trusted := key.body.root
    machine := ← IO.mkRef (some (Signer.resume loaded.generation loaded.branch))
    buildSlot := inst.slotKeys hashes
    slots := ← IO.mkRef [] }

/-- The trees and checkpoints of a slot on the path to `address`. Slots
off that path are dropped, so the cache holds one slot per level. -/
private def keysOf (s : Session p) (address : List Nat) (slot : V3.Slot p) :
    IO (V3.SlotKeys p) := do
  let live := (← s.slots.get).filter (·.slot.val.isPrefixOf address)
  match live.find? (·.slot.val == slot.val) with
  | some keys =>
    s.slots.set live
    return keys
  | none =>
    let keys ← s.buildSlot slot
    unless keys.slot.val == slot.val do throw <| IO.userError "wrong slot"
    s.slots.set (keys :: live)
    return keys

/-- A slot signs only when its rebuilt descriptor is the one that storage
holds for it. That is the public key's for the root and the certificate's
for a child. -/
private def certified (s : Session p) (keys : V3.SlotKeys p) (parents : List Bytes) : Bool :=
  let stored : Option Descriptor :=
    match keys.slot.val.getLast?, parents.getLast? with
    | none, none => some s.trusted
    | some i, some cert =>
      ((childRecord p).decode cert).bind fun child =>
        if child.position == i then some child.next else none
    | _, _ => none
  match stored.bind (descriptor p).encode, (descriptor p).encode keys.descriptor with
  | some held, some built => held == built
  | _, _ => false

/-- Build what the planned call needs: the trees of its slot, the child
descriptor if it certifies one, and the framed bytes. Nothing is reserved
yet, so a failure here spends no position. -/
private def prepare (s : Session p) (plan : Allocator.Plan) (request : Request) :
    IO (Except String (Ready p)) := do
  let q := plan.call request
  let some (slot, _) := V3.locate? p q.address | return .error "address"
  let keys ← s.keysOf q.address slot
  unless s.certified keys plan.parents do return .error "stored descriptor"
  let some framed ← s.inst.frame s.hashes (s.keysOf q.address) s.root q (some keys.chain)
    | return .error "framing"
  return .ok ⟨q, keys, framed⟩

/-- Feed one input and perform the effect that comes back, until the
request ends. Only a clean end puts the machine back. -/
private partial def drive (s : Session p) (M : Signer.Machine) (x : Signer.Input)
    (ready : Option (Ready p) := none) : IO Reply := do
  s.tap x
  let r := Signer.step p M x
  let state := r.machine.state
  match r.output with
  | .persist next =>
    -- §6 order: prepare the call, then reserve its position.
    let ready : Except String (Option (Ready p)) ← match Signer.upcoming p r.machine with
      | none => pure (.ok none)
      | some (plan, request) => (·.map some) <$> s.prepare plan request
    match ready with
    | .error reason => return .failed reason
    | .ok ready =>
      match Signer.afterCommit (← s.store.commit state.epoch state.phase.stored next) with
      | .ok input => s.drive r.machine input ready
      | .error reply => return reply
  | .reserved _ =>
    let some ready := ready | return .failed "reservation without preparation"
    unless ready.keys.blocks.any (·.reservedLeaf? state state.epoch |>.isSome) do
      return .failed "no block for the reservation"
    -- A fenced owner stops here, before XMSS.
    unless ← s.store.owns state.epoch do return .lostOwnership
    s.drive r.machine .enter (some ready)
  | .call q =>
    let some ready := ready | return .failed "call without preparation"
    unless ready.call == q do return .failed "call differs from its preparation"
    -- The reservation selects the block and the leaf. Other blocks hash nothing.
    let signed ← ready.keys.blocks.findSomeM? fun block =>
      Xmss.signReserved s.hashes block state state.epoch ready.framed.input
    let some sig := signed | return .failed "no block for the reservation"
    let record := ready.framed.header ++ sig
    let canonical := match q.document with
      | none => ((childRecord p).decode record).isSome
      | some _ => ((messageRecord p).decode record).isSome
    unless canonical do return .failed "record encoding"
    s.drive r.machine (.returned record)
  | .signature bytes =>
    unless ((signature p).decode bytes).isSome do return .failed "signature encoding"
    s.machine.set (some r.machine)
    return .signature bytes
  | .exhausted =>
    s.machine.set (some r.machine)
    return .exhausted
  | .refused =>
    s.machine.set (some M)
    return .refused
  | .stopped | .recovered => return .failed "unexpected machine output"

/-- Sign one document at the next position. A busy or closed session
answers `closed` without changing anything. Once admitted, a request
leaves the session open only on a signature, `exhausted` or `refused`.
An exception from the provider or the store closes it. -/
def sign (s : Session p) (request : Request) : IO Reply := do
  -- A separate take and set could overwrite the machine another thread just returned.
  let some M ← s.machine.swap none | return .closed
  s.drive M (.sign request)

end Session
end Cylor.Host
