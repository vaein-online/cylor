/-
History revision 2 on real bytes. The publisher asks the v3 signer for one
signature and files one row. The reader makes one `V3.verify` call per
record. The host interprets the effects of `Publisher.Program` and
`Reader.Program` and runs `History.compare` for comparison.
-/
import CylorSigner
import Cylor.Publishing
import Cylor.Reading

namespace Cylor.Host

open Cylor.Crypto Cylor.Wire
open Cylor.History (Pin Comparison)
open Cylor.Publisher (Row View Program)

/-! Publication. -/

/-- The committed rows of one root, for all of its applications. Each
operation is atomic.

`view` reads together the number of rows of an application, its row at
index `k` and its newest row.

`append` adds `row` as record `row.k` for the current owner only. It
answers `acknowledged` only when the row is durable, `fenced` when another
generation owns the root, and `uncertain` otherwise. An application that
does not hold exactly `row.k` rows is `uncertain`, since an earlier write
may have landed. Owner generations are those of the signer's `Store`. -/
structure Ledger where
  view : (app : Bytes) → (k : Nat) → IO View
  append : (generation : Nat) → (app : Bytes) → (row : Row) → IO Ack

/-- One owner generation of a root that publishes histories. All of its
applications and its plain signatures take positions from one signer.
`free` is taken for the whole of a request, from its first read to its
reply, and given back only after a clean end. So requests never overlap,
and a failed publisher never works again.

`free` is only ever swapped and set. Each is one atomic exchange. The
runtime's `get` and `modifyGet` are two, and a `set` from another thread
that lands between them is lost. -/
structure HistoryPublisher (p : Profile) where
  session : Session p
  ledger : Ledger
  generation : Nat
  publicKey : Bytes
  free : IO.Ref Bool
  /-- The signer machine as the session drives it. -/
  shadow : IO.Ref Signer.Machine
  /-- The reserved address of the signature that was released last. -/
  address : IO.Ref (Option (List Nat))

namespace HistoryPublisher

variable {p : Profile}

/-- Follow the session's machine and note the reserved address when it
releases a signature. The machine is the only source of that address. -/
private def follow (p : Profile) (shadow : IO.Ref Signer.Machine)
    (address : IO.Ref (Option (List Nat))) (x : Signer.Input) : IO Unit := do
  let M ← shadow.get
  let r := Signer.step p M x
  if let .signature _ := r.output then address.set (Publisher.releaseAddress M)
  shadow.set r.machine

/-- Take ownership of the root. `tap` sees every input of the signer machine. -/
def «open» (hashes : Hashes IO) (store : Store) (ledger : Ledger) (p : Profile)
    (seed : Digest64) (tap : Signer.Input → IO Unit := fun _ => pure ()) :
    IO (Except Reply (HistoryPublisher p)) := do
  let shadow ← IO.mkRef Signer.start
  let address ← IO.mkRef none
  match ← Session.open hashes store p seed fun x => do follow p shadow address x; tap x with
  | .error reply => return .error reply
  | .ok session =>
    let some M ← session.machine.get | return .error .closed
    shadow.set M
    let key : TrustedKey := ⟨p, ofArray session.inst.id.val, session.trusted⟩
    let some publicKey := key.encode | return .error (.failed "stored public key")
    return .ok ⟨session, ledger, M.state.epoch, publicKey, ← IO.mkRef true, shadow, address⟩

/-- `R`, the application and SHA3-512. -/
def domain (P : HistoryPublisher p) (app : Bytes) : History.DomainM IO :=
  Publisher.domainM P.session.hashes (ofArray P.session.root.val) app

/-- Take the publisher for one request. `false` when it is closed or busy. -/
private def enter (P : HistoryPublisher p) : IO Bool := P.free.swap false

/-- Give the publisher back after a clean end. -/
private def leave (P : HistoryPublisher p) : IO Unit := P.free.set true

/-- No later request reaches the signer or the ledger. -/
private def close (P : HistoryPublisher p) : IO Unit := do
  P.free.set false
  P.session.machine.set none

/-- Interpret one effect and give its answer to the machine. -/
private def drive (P : HistoryPublisher p) : Program α → IO α
  | .done reply => pure reply
  | .view app k next => do P.drive (next (← P.ledger.view app k))
  | .admit app k doc rows next => do
    P.drive (next (← Publisher.admitM p (P.domain app) rows k doc))
  | .sign request next => do
    P.address.set none
    let reply ← P.session.sign request
    -- The tap precedes the session's final encoding check. Only an
    -- actual release carries an address back to the program.
    let addr ← if reply matches .signature _ then P.address.get else pure none
    P.drive (next reply addr)
  | .verify r sig next => do
    P.drive (next (← V3.verify P.session.hashes P.publicKey r.context r.message sig))
  | .row app k before doc address sig next => do
    P.drive (next (← Publisher.rowM (P.domain app) k before doc address sig))
  | .append app row next => do
    P.drive (next (← P.ledger.append P.generation app row))

/-- Publish `document` as record `k` of `app`. A committed index answers
with its stored package and reaches neither the signer nor the ledger's
`append`. Only the next index is signed. `package`, `conflict`, `refused`
and `exhausted` leave the publisher open. A request made while another
runs answers `closed` and changes nothing. Every other reply closes the
publisher, and so does an exception from the ledger or the provider at
any step. A position that was reserved stays spent. -/
def publish (P : HistoryPublisher p) (app : Bytes) (k : Nat) (document : Bytes) :
    IO Published := do
  unless ← P.enter do return .closed
  try
    let reply ← P.drive (.publish app k document)
    if reply.clean then P.leave else P.close
    return reply
  catch e =>
    P.close
    throw e

/-- An ordinary v3 signature at the next position of the same allocator.
A context in either history namespace is refused before anything is
reserved. -/
def plain (P : HistoryPublisher p) (context document : Bytes) : IO Reply := do
  unless ← P.enter do return .closed
  try
    let reply ← P.drive (.plain ⟨context, document⟩)
    if reply.clean then P.leave else P.close
    return reply
  catch e =>
    P.close
    throw e

/-- The committed package and skip entry of one record. A closed
publisher reads nothing. Open a new one to learn what was committed. -/
def recover (P : HistoryPublisher p) (app : Bytes) (k : Nat) : IO Recovered := do
  unless ← P.enter do return .closed
  try
    let reply ← P.drive (.recover app k)
    P.leave
    return reply
  catch e =>
    P.close
    throw e

end HistoryPublisher

/-! Reading. -/

/-- `Pin.verifier` at `IO`, written out. A closure made in polymorphic
code calls the generic `V3.verify`, whose walk along a disclosure chain
then needs stack in proportion to the position. Written here, the
verifier is compiled for `IO` and that walk is a loop. -/
def verifier (hashes : Hashes IO) (pin : Pin) : History.Verifier IO where
  profile := pin.key.profile
  domain := pin.domain hashes
  verify x doc sig := do
    match ← V3.verify hashes pin.publicKey x doc ((signature pin.key.profile).put sig) with
    | some address => return decide (address = sig.address)
    | none => return false

theorem verifier_eq (hashes : Hashes IO) (pin : Pin) :
    verifier hashes pin = pin.verifier hashes := rfl

/-- `History.checks` at `IO`, written out for the same reason. The walk
along a bridge is a loop. -/
def checks (hashes : Hashes IO) (pin : Pin) : Reader.Checks IO where
  endpoint r := History.endpoint (verifier hashes pin) r
  bridge h e input :=
    History.classify e <$>
      History.scan pin.key.profile (pin.domain hashes) h (e.k - h.count) input

theorem checks_eq (hashes : Hashes IO) (pin : Pin) :
    checks hashes pin = History.checks (pin.verifier hashes) := rfl

/-- Where a reader keeps what must survive a restart. Each operation is
atomic and answers `true` only when its write is durable. After `false`
the write may or may not have landed.

`create` stores the first image and fails when the shelf holds one. `save`
replaces the image: the signed records that the reader keeps and its
coverage. `keep` appends one conflict tuple. -/
structure Shelf where
  create : Reader.Stored → IO Bool
  save : Reader.Stored → IO Bool
  keep : Reader.Evidence → IO Bool

/-- One reader of one history: a pinned key, an application and an archive
policy. Its checkpoint changes only by an accepted record that the shelf
confirmed. A request takes `free` and gives it back only after a clean
end, as in the publisher. So requests never overlap, and after an
unconfirmed save the reader never works again from a checkpoint that the
shelf may have replaced. -/
structure HistoryReader where
  hashes : Hashes IO
  pin : Pin
  shelf : Shelf
  /-- The pinned scope and the genesis commitment. -/
  frame : Reader.Config
  /-- Only ever swapped and set, as in the publisher. -/
  free : IO.Ref Bool
  /-- Read and written only by the request that holds `free`. -/
  checkpoint : IO.Ref Reader.Checkpoint

namespace HistoryReader

/-- The two checks under the pinned key. No other verifier is ever built. -/
def checks (R : HistoryReader) : Reader.Checks IO := Host.checks R.hashes R.pin

private def start (hashes : Hashes IO) (shelf : Shelf) (publicKey app : Bytes) (archive : Bool) :
    IO (Option HistoryReader) := do
  let some pin ← History.pin hashes publicKey app | return none
  let genesis := (← History.initialHead (pin.domain hashes)).commitment
  let frame := Reader.frame ⟨publicKey, app, archive⟩ genesis
  return some ⟨hashes, pin, shelf, frame, ← IO.mkRef false, ← IO.mkRef Reader.initial⟩

/-- A new reader at genesis, on a shelf that holds nothing. There is no
reader if the key bytes do not decode or the shelf refuses. An existing
image is never replaced: use `reopen` for it. -/
def create (hashes : Hashes IO) (shelf : Shelf) (publicKey app : Bytes) (archive : Bool) :
    IO (Option HistoryReader) := do
  let some R ← start hashes shelf publicKey app archive | return none
  unless ← shelf.create (Reader.save R.frame Reader.initial) do return none
  R.free.set true
  return some R

/-- Only the program selects the next operation. An exception aborts
the request before it can release the reader. -/
private def drive (R : HistoryReader) : Reader.Program α → IO α
  | .done reply => pure reply
  | .take next => do R.drive (next (← R.free.swap false))
  | .read next => do R.drive (next (← R.checkpoint.get))
  | .check c r d next => do R.drive (next (← Reader.receiveM R.frame R.checks c r d))
  | .save image next => do R.drive (next (← R.shelf.save image))
  | .keep evidence next => do R.drive (next (← R.shelf.keep evidence))
  | .restore image next => do R.drive (next (← Reader.reopenM R.frame R.checks image))
  | .install c next => do
    R.checkpoint.set c
    R.drive next
  | .release next => do
    R.free.set true
    R.drive next

/-- Restart from a stored image. The image must carry this key, this
application and this archive policy, and every kept record must
authenticate again. Otherwise there is no reader. -/
def reopen (hashes : Hashes IO) (shelf : Shelf) (publicKey app : Bytes) (archive : Bool)
    (stored : Reader.Stored) : IO (Option HistoryReader) := do
  let some R ← start hashes shelf publicKey app archive | return none
  unless ← R.drive (.reopen stored) do return none
  return some R

/-- One record, with the bridge and choices of the caller. An acceptance
is saved before the checkpoint moves. A conflict is kept as evidence and
moves nothing. An unconfirmed save, or an exception, closes the reader. -/
def receive (R : HistoryReader) (record : Reader.Record) (delivery : Reader.Delivery := {}) :
    IO Received :=
  R.drive (.receive R.frame record delivery)

/-- The checkpoint, unless the reader is closed or another request is
running. It is a request like `receive`. `Reader.head`,
`Reader.verifiedPrefix` and `Reader.complete` read the result under
`R.frame`. A head alone never says that every signature up to it was
checked. -/
def current (R : HistoryReader) : IO (Option Reader.Checkpoint) :=
  R.drive .current

end HistoryReader

/-- Compare two signed records under one pinned key and application. A
bridge runs from the lower record to the higher one. A conflict comes
with the tuple that reproduces it. -/
def compare (hashes : Hashes IO) (pin : Pin) (left right : Reader.Record)
    (bridge : Option ByteArray := none) : IO (Comparison × Option Reader.Evidence) := do
  let result ← History.compare (verifier hashes pin) left right bridge
  return (result, History.evidence left right result)

end Cylor.Host
