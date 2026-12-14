/-
Test bench for the signer host. It reads one command per line and
answers with one line. Storage lives in memory, loses acknowledgements on
request and outlives every session. Only use with public test seeds.
-/
import CylorOpenSSL
import CylorSigner

open Cylor Cylor.Crypto Cylor.Wire Cylor.Host
open Cylor.Allocator (Branch certificates)

private def requireSome (x : Option α) (msg : String) : IO α :=
  match x with
  | some a => pure a
  | none => throw <| IO.userError msg

private def hexDigit (n : Nat) : Char := "0123456789abcdef".get ⟨n⟩

private def hex (bytes : Bytes) : String :=
  String.mk (bytes.flatMap fun b => [hexDigit (b.val / 16), hexDigit (b.val % 16)])

/-- A loop, so that a long document needs no deep stack. -/
private def unhex (s : String) : Option Bytes := do
  if s == "-" then return []
  let value (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let digits := s.toList.toArray
  guard (digits.size % 2 == 0)
  let mut bytes : Array Byte := Array.mkEmpty (digits.size / 2)
  for i in [0:digits.size / 2] do
    bytes := bytes.push (Fin.ofNat' 256 ((← value digits[2 * i]!) * 16 + (← value digits[2 * i + 1]!)))
  return bytes.toList

private def digits (address : List Nat) : String := "/".intercalate (address.map toString)

/-- What an upcoming write does. Each number counts writes from now. -/
inductive Fault where
  /-- The write is lost, and so is its answer. -/
  | lostOld
  /-- The write lands. Only its answer is lost. -/
  | lostNew
  /-- The write lands and is acknowledged. Before the owner acts on the
  answer, another owner acquires the root and stops again. -/
  | replaced

structure Disk where
  publicKey : Bytes
  generation : Nat
  branch : Branch

/-- A randomizer failure stops the call before its message hash. In that
case the provider has seen only the 32-byte index, never the message. -/
inductive Seen where
  | randomizer (leaf : ByteArray)
  | message (root leaf input : ByteArray)

inductive Target where
  | randomizer
  | message
  | chain

structure Bench (p : Profile) where
  seed : Digest64
  disk : IO.Ref (Option Disk)
  faults : IO.Ref (List (Nat × Fault))
  /-- Count down to XMSS entry, so tree construction cannot trip a fault. -/
  trip : IO.Ref (Nat × Target)
  armed : IO.Ref (Option Target)
  /-- During sign, only the disclosure links use SHA3-512. -/
  counting : IO.Ref Bool
  links : IO.Ref Nat
  failLink : IO.Ref (Option Nat)
  seen : IO.Ref (Array Seen)
  /-- Every input of the one logical signer since key generation. A
  session that storage has fenced is no longer that signer. -/
  trail : IO.Ref (Array Signer.Input)
  shadow : IO.Ref Signer.Machine
  sessions : IO.Ref (Array (Session p))
  owner : IO.Ref (Option Nat)
  current : IO.Ref (Option Nat)
  /-- Make a competing request at the next XMSS entry. -/
  overlap : IO.Ref Bool
  /-- Trees built so far. They depend on the seed alone, so each new
  session gets them and need not build them again. -/
  trees : IO.Ref (List (V3.SlotKeys p))
  /-- A stored certificate is altered, so storage and the replayed
  machine differ on purpose. -/
  altered : IO.Ref Bool

namespace Bench

variable {p : Profile}

private def note (b : Bench p) (x : Signer.Input) : IO Unit := do
  b.trail.modify (·.push x)
  b.shadow.modify fun M => (Signer.step p M x).machine

/-- Fail just once. The randomizer is the first PRF after entry, before
any WOTS+ key or mask. Domain 0 is F inside a nonempty chain. -/
private def failOnce (b : Bench p) (location := "") : IO Unit := do
  b.armed.set none
  throw <| IO.userError s!"provider failure{location}"

private def sha512 (b : Bench p) (input : ByteArray) : IO Digest64 := do
  let target ← b.armed.get
  if input.size ≥ 256 ∧ ofArray (input.extract 0 64) == be 64 2 then
    b.seen.modify (·.push (.message (input.extract 128 192) (input.extract 192 256)
      (input.extract 256 input.size)))
    if target matches some .message then b.failOnce
  if target matches some .randomizer then
    if input.size == 160 && ofArray (input.extract 0 64) == be 64 3 then
      b.seen.modify (·.push (.randomizer (input.extract 128 160)))
      b.failOnce " randomizer"
  if target matches some .chain then
    if input.size == 192 && ofArray (input.extract 0 64) == be 64 0 then b.failOnce " chain"
  openSSL.sha512 input

private def hashes (b : Bench p) : Hashes IO where
  sha512 := b.sha512
  sha3_512 input := do
    unless ← b.counting.get do return ← openSSL.sha3_512 input
    let count ← b.links.modifyGet fun n => (n + 1, n + 1)
    if (← b.failLink.get) == some count then
      b.failLink.set none
      b.failOnce " link"
    openSSL.sha3_512 input

private def store (b : Bench p) : Store where
  create publicKey := do
    if (← b.disk.get).isSome then return false
    b.disk.set (some ⟨publicKey, 0, .next 0⟩)
    return true
  acquire := do
    let some d ← b.disk.get | return none
    b.disk.set (some { d with generation := d.generation + 1 })
    return some ⟨d.generation + 1, d.publicKey, d.branch⟩
  owns generation := do
    let some d ← b.disk.get | return false
    return generation == d.generation
  commit generation expected next := do
    let some d ← b.disk.get | return .uncertain
    if generation ≠ d.generation then return .fenced
    if expected ≠ d.branch then return .uncertain
    let due : Option Fault ← b.faults.modifyGet fun fs =>
      ((fs.find? (·.1 == 1)).map (·.2), (fs.filter (·.1 != 1)).map fun (n, f) => (n - 1, f))
    match due with
    | none =>
      b.disk.set (some { d with branch := next })
      return .acknowledged
    | some .lostOld =>
      b.note (.wrote (.uncertain false))
      return .uncertain
    | some .lostNew =>
      b.disk.set (some { d with branch := next })
      b.note (.wrote (.uncertain true))
      return .uncertain
    | some .replaced =>
      b.disk.set (some { d with branch := next, generation := d.generation + 1 })
      -- For the one logical signer the write landed and the owner stopped.
      -- The other owner then recovered and stopped without signing.
      for x in [.wrote (.uncertain true), .recover, .interrupt] do b.note x
      b.owner.set none
      return .acknowledged

private def stopped (b : Bench p) : IO Bool := do
  match (← b.shadow.get).state.phase with
  | .stopped _ => return true
  | _ => return false

/-- The owner stopped by itself. With a write pending, that write was
never sent. Otherwise the owner was interrupted where it stood. -/
private def halt (b : Bench p) : IO Unit := do
  unless ← b.stopped do
    match (← b.shadow.get).work with
    | .reserving _ | .activating _ => b.note (.wrote (.uncertain false))
    | _ => b.note .interrupt
  b.owner.set none

/-- A new owner. Whatever ran before is interrupted first. The loaded
state must be the state of the replayed machine. A cold start also
forgets the trees, as a real restart does. -/
def «open» (b : Bench p) (seed : Digest64) (cold := false) : IO String := do
  b.halt
  if cold then b.trees.set []
  let number := (← b.sessions.get).size
  let tap x := do
    if (← b.owner.get) == some number then b.note x
    if x matches .enter then
      let (left, target) ← b.trip.get
      if left > 0 then
        b.trip.set (left - 1, target)
        if left == 1 then b.armed.set (some target)
      if ← b.overlap.swap false then
        -- The reservation is durable. Keep this request here until the
        -- other thread has tried to sign on the very same session.
        let session ← requireSome (← b.sessions.get)[number]? "no such session"
        let before := (← b.trail.get).size
        let other ← IO.asTask (prio := .dedicated) (session.sign ⟨[], []⟩)
        unless (← IO.ofExcept other.get) == .closed do
          throw <| IO.userError "overlapping request was not refused"
        unless (← b.trail.get).size == before do
          throw <| IO.userError "overlapping request reached the machine"
  match ← Session.open b.hashes b.store p seed tap with
  | .error reply =>
    -- Ownership was taken before the check failed.
    unless reply == .storageError do
      b.note .recover
      b.note .interrupt
    return s!"error {repr reply}"
  | .ok session =>
    b.note .recover
    session.slots.set (← b.trees.get)
    b.sessions.modify (·.push session)
    b.owner.set (some number)
    b.current.set (some number)
    let some M ← session.machine.get | throw <| IO.userError "opened closed"
    let model ← b.shadow.get
    let same := match M.state.phase, model.state.phase with
      | .idle loaded, .idle replayed => loaded == replayed
      | _, _ => false
    unless (same || (← b.altered.get)) && M.state.epoch == model.state.epoch &&
        M.work == model.work do
      throw <| IO.userError "loaded state differs from the replayed machine"
    return s!"opened {M.state.epoch} {number}"

private def reply (r : Reply) : String :=
  match r with
  | .signature bytes => s!"signature {hex bytes}"
  | .exhausted => "exhausted"
  | .refused => "refused"
  | .storageError => "storage-error"
  | .lostOwnership => "lost-ownership"
  | .closed => "closed"
  | .failed reason => s!"failed {reason}"

/-- Returns the reply and the number of XMSS calls that it took. -/
def sign (b : Bench p) (context message : Bytes) : IO (String × Nat) := do
  b.links.set 0
  let some number ← b.current.get | do
    b.failLink.set none
    return ("closed", 0)
  let session ← requireSome (← b.sessions.get)[number]? "no such session"
  let before := (← b.seen.get).size
  b.counting.set true
  let result ← (session.sign ⟨context, message⟩).toBaseIO
  b.counting.set false
  b.failLink.set none  -- An unused fault expires with this request.
  let calls := (← b.seen.get).size - before
  let built ← session.slots.get
  b.trees.modify fun known =>
    known ++ built.filter fun k => !known.any (·.slot.val == k.slot.val)
  -- A session without a machine has closed. Nothing of it survives.
  if (← b.owner.get) == some number && (← session.machine.get).isNone then b.halt
  match result with
  | .ok r => return (reply r, calls)
  | .error e => return (s!"crashed {e}", calls)

/-- Race two threads on an exhausted session. Each request that gets in
must give the machine back. Keep these no-ops out of the recursive replay. -/
def race (b : Bench p) (count : Nat) : IO String := do
  let number ← requireSome (← b.current.get) "no session"
  let session ← requireSome (← b.sessions.get)[number]? "no such session"
  let M ← requireSome (← session.machine.get) "session closed"
  let request : Allocator.Request := ⟨[], []⟩
  unless (Signer.step p M (.sign request)).output == .exhausted do
    throw <| IO.userError "race needs an exhausted session"
  let shared := { session with tap := fun _ => pure () }
  let loop : IO Nat := do
    let mut closed := 0
    for _ in [:count] do
      match ← shared.sign request with
      | .closed => closed := closed + 1
      | .exhausted => pure ()
      | _ => throw <| IO.userError "unexpected reply on exhausted session"
    return closed
  let first ← IO.asTask (prio := .dedicated) loop
  let second ← IO.asTask (prio := .dedicated) loop
  let closed := (← IO.ofExcept first.get) + (← IO.ofExcept second.get)
  return s!"raced {closed} {reply (← session.sign request)}"

/-- Spend the next positions without signing, to reach far addresses.
Each round is what an owner does that loses the answer to a reservation
which landed: the burn is stored, the owner stops and the next one
recovers. The rounds run on the pure machine and write storage directly.
No host takes part, so no trees are built. A real owner opens at the end.
The signer itself has no such operation and no address selector. -/
def skip (b : Bench p) (count : Nat) : IO String := do
  b.owner.set none
  let acquire : IO Unit := do
    let d ← requireSome (← b.disk.get) "no record"
    b.disk.set (some { d with generation := d.generation + 1 })
    b.note .recover
  if ← b.stopped then acquire
  for _ in [:count] do
    let request : Signer.Input := .sign ⟨[], []⟩
    let .persist next := (Signer.step p (← b.shadow.get) request).output
      | throw <| IO.userError "nothing left to skip"
    b.note request
    let d ← requireSome (← b.disk.get) "no record"
    b.disk.set (some { d with branch := next })
    b.note (.wrote (.uncertain true))
    acquire
  unless (← b.open b.seed).startsWith "opened" do throw <| IO.userError "skip reopen"
  return s!"skipped {count}"

/-- Add 128 to one byte. Doing it twice restores the bytes. -/
private def alter (k : Nat) (bytes : Bytes) : Bytes :=
  bytes.enum.map fun (j, x) => if j == k then Fin.ofNat' 256 (x.val + 128) else x

/-- Alter the descriptor inside the deepest stored certificate. -/
private def alterLast : Branch → Branch
  | .next i => .next i
  | .active i cert (.next n) => .active i (alter 68 cert) (.next n)
  | .active i cert child => .active i cert (alterLast child)

/-- Make storage hold bytes that the signer never wrote. -/
def tamper (b : Bench p) (what : String) : IO String := do
  let d ← requireSome (← b.disk.get) "no record"
  match what with
  | "key" => b.disk.set (some { d with publicKey := alter (d.publicKey.length - 1) d.publicKey })
  | "certificate" =>
    b.disk.set (some { d with branch := alterLast d.branch })
    b.altered.modify (!·)
  | _ => throw <| IO.userError "unknown target"
  return "altered"

/-- The active child at each level, then the next position of the
deepest active slot. -/
private def frontier : Branch → List Nat
  | .next i => [i]
  | .active i _ child => i :: frontier child

def stored (b : Bench p) : IO String := do
  let d ← requireSome (← b.disk.get) "no record"
  let certs := (certificates d.branch).map fun c => " " ++ hex c
  return s!"stored {d.generation} {digits (frontier d.branch)}{String.join certs}"

/-- Replay the logical signer's inputs from key generation on the pure
machine. Print each call that it requested, with its document, next to
the hash input observed by the provider. Storage must hold the machine's
branch. A stopped machine is one generation ahead of storage until the
next owner acquires. `Signer.run` recurses once per input, so this suits
journals of test size. -/
def audit (b : Bench p) (out : IO.FS.Stream) : IO Unit := do
  let run := Signer.run p Signer.start (← b.trail.get).toList
  let d ← requireSome (← b.disk.get) "no record"
  let requested := Signer.called run.outputs
  let seen ← b.seen.get
  let ahead := match run.machine.state.phase with
    | .stopped _ => 1
    | _ => 0
  let agrees := run.machine.state.phase.stored == d.branch &&
    run.machine.state.epoch == d.generation + ahead && requested.length == seen.size
  out.putStrLn s!"audit {if agrees then "ok" else "mismatch"} {run.journal.length} {seen.size}"
  for q in requested, s in seen.toList do
    let document := match q.document with
      | some r => s!"message {hex r.context}. {hex r.message}."
      | none => "child . ."
    let observed := match s with
      | .randomizer leaf => s!"{hex (ofArray leaf)} randomizer ."
      | .message root leaf input =>
        s!"{hex (ofArray leaf)} {hex (ofArray root)} {hex (ofArray input)}"
    out.putStrLn s!"call {digits q.address} {document} {observed}"

end Bench

private def number (s : String) : IO Nat := requireSome s.toNat? "expected a number"

private def bytes (s : String) : IO Bytes := requireSome (unhex s) "expected hex"

def main (args : List String) : IO Unit := do
  let [profile, seedHex] := args | throw <| IO.userError "usage: checkSigning PROFILE SEED"
  let code ← number profile
  let p := Profile.ofByte (← if h : code < 256 then pure (⟨code, h⟩ : Fin 256)
    else throw <| IO.userError "profile")
  let seedBytes ← bytes seedHex
  let seed ← requireSome (digest? (toArray seedBytes)) "master seed length"
  let other ← requireSome (digest? (toArray (seedBytes.map (Fin.ofNat' 256 <| ·.val + 1))))
    "master seed length"
  let b : Bench p := {
    seed, disk := ← IO.mkRef none, faults := ← IO.mkRef [], trip := ← IO.mkRef (0, .message)
    armed := ← IO.mkRef none, counting := ← IO.mkRef false
    links := ← IO.mkRef 0, failLink := ← IO.mkRef none
    seen := ← IO.mkRef #[], trail := ← IO.mkRef #[], shadow := ← IO.mkRef Signer.start
    sessions := ← IO.mkRef #[], owner := ← IO.mkRef none, current := ← IO.mkRef none
    overlap := ← IO.mkRef false, trees := ← IO.mkRef [], altered := ← IO.mkRef false }
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let answer ← match line.trim.splitOn " " with
      | ["generate"] => do
        let root ← requireSome (← generate b.hashes p seed) "root encoding"
        unless ← b.store.create root.bytes do throw <| IO.userError "record exists"
        pure s!"key {hex root.bytes} {hex (ofArray root.identifier.val)}"
      | ["open"] => b.open seed
      | ["open", "cold"] => b.open seed (cold := true)
      | ["open", "other"] => b.open other
      | ["use", n] => do
        b.current.set (some (← number n))
        pure "using"
      | ["crash"] => do
        b.current.set none
        b.halt
        pure "crashed"
      | ["race", count] => b.race (← number count)
      | ["overlap"] => do
        b.overlap.set true
        pure "armed"
      | ["sign", context, message] => do
        let (answer, calls) ← b.sign (← bytes context) (← bytes message)
        if ← b.overlap.get then throw <| IO.userError "no XMSS entry to overlap"
        pure s!"{calls} {answer}"
      | ["lose", kind, n] => do
        let fault ← match kind with
          | "old" => pure Fault.lostOld
          | "new" => pure Fault.lostNew
          | "owner" => pure Fault.replaced
          | _ => throw <| IO.userError "unknown fault"
        b.faults.modify (((← number n), fault) :: ·)
        pure "armed"
      | ["links"] => do pure (toString (← b.links.get))
      | ["trip", "link", n] => do
        b.failLink.set (some (← number n))
        pure "armed"
      | ["trip", target] => do
        match target with
        | "randomizer" => b.trip.set (1, .randomizer)
        | "chain" => b.trip.set (1, .chain)
        | n => b.trip.set (← number n, .message)
        pure "armed"
      | ["skip", n] => b.skip (← number n)
      | ["tamper", what] => b.tamper what
      | ["stored"] => b.stored
      | ["audit"] => do
        b.audit out
        pure "end"
      | _ => throw <| IO.userError s!"unknown command {line}"
    out.putStrLn answer
    out.flush
