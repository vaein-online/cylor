/-
Test bench for history revision 2 on real signatures. It reads one command
per line and answers with one line. Storage lives in memory, loses
answers on request and outlives every publisher. Only use with test seeds.
-/
import CylorOpenSSL
import HistoryIO
import TestHashes

open Cylor.HistoryIO

open Cylor Cylor.Crypto Cylor.Wire Cylor.Host
open Cylor.Allocator (Branch)
open Cylor.Publisher (Row View Job Command Report)

private def found (hay needle : ByteArray) : Bool := Id.run do
  if hay.size < needle.size then return false
  for i in [0:hay.size - needle.size + 1] do
    if (hay.extract i (i + needle.size)).data == needle.data then return true
  return false

/-- The provider, watched. `seen` holds the message of every XMSS message
hash of the current command. Algorithm 12 hashes
`toByte(2, 64) || r || root || toByte(leaf, 64) || M` once per XMSS
signature made or verified, and no other SHA-512 input starts with that
pad. `table` holds every SHA3-512 call from `generate` on, for the replay
in `audit`. A bench that only reads keeps none. -/
structure Watch where
  seen : IO.Ref (Array ByteArray)
  table : IO.Ref (Array (Bytes × Bytes))
  recording : IO.Ref Bool
  /-- Fail SHA3-512 once on this exact frame supplied by the model. -/
  trip : IO.Ref (Option ByteArray)
  /-- For a single-level publish, disturb only the verification's message hash. -/
  spoilCheck : IO.Ref Bool

def Watch.hashes (w : Watch) : Hashes IO where
  sha512 input := do
    if input.size ≥ 256 ∧ ofArray (input.extract 0 64) == be 64 2 then
      w.seen.modify (·.push (input.extract 256 input.size))
      if (← w.seen.get).size == 2 then
        if ← w.spoilCheck.swap false then
          return ← openSSL.sha512 (input.push 0)
    openSSL.sha512 input
  sha3_512 input := do
    if let some frame ← w.trip.get then
      if input.data == frame.data then
        w.trip.set none
        throw <| IO.userError "provider failure"
    let out ← openSSL.sha3_512 input
    if ← w.recording.get then w.table.modify (·.push (ofArray input, ofArray out.val))
    return out

/-! Publication. -/

/-- What an upcoming write does. Each number counts writes from now. -/
inductive Fault where
  /-- The write is lost, and so is its answer. -/
  | lostOld
  /-- The write lands. Only its answer is lost. -/
  | lostNew
  /-- Another owner acquires the root first, so the write is fenced. -/
  | replaced

structure Disk where
  publicKey : Bytes
  generation : Nat
  branch : Branch

structure Bench (p : Profile) where
  seed : Digest64
  watch : Watch
  disk : IO.Ref (Option Disk)
  /-- The committed rows of each application. -/
  rows : IO.Ref (List (Bytes × Array Row))
  /-- Faults of the signer's branch writes and of the row writes. -/
  faults : IO.Ref (List (Nat × Fault))
  rowFaults : IO.Ref (List (Nat × Fault))
  /-- The next read of the rows throws. -/
  blind : IO.Ref Bool
  /-- A second request to make while the next row is being filed, and
  what it was answered. -/
  overlap : IO.Ref (Option (Bytes × Nat × Bytes))
  echo : IO.Ref String
  /-- Every input of the one logical signer since key generation. -/
  trail : IO.Ref (Array Signer.Input)
  shadow : IO.Ref Signer.Machine
  /-- The same run as commands of the abstract publisher, and every reply
  that a client saw. `audit` replays one and compares the other. -/
  commands : IO.Ref (Array Command)
  replies : IO.Ref (Array Report)
  job : IO.Ref Job
  publishers : IO.Ref (Array (HistoryPublisher p))
  owner : IO.Ref (Option Nat)
  current : IO.Ref (Option Nat)
  /-- Trees built so far. They depend on the seed alone. -/
  trees : IO.Ref (List (V3.SlotKeys p))

namespace Bench

variable {p : Profile}

/-- The publisher commands that one signer input stands for. A
reservation is submitted when its write is answered. A bottom call of a
plain job is finished at once, and that of a publish job by its row write. -/
private def translate (M : Signer.Machine) (out : Signer.Output) (job : Job) :
    Signer.Input → List Command
  | .sign _ => match out with
    | .persist _ => []
    | _ => [.submit job .acknowledged]
  | .wrote w => match M.work with
    | .reserving _ => [.submit job w]
    | .activating _ =>
      .finish w :: (if out == .exhausted then [.submit job .acknowledged] else [])
    | _ => []
  | .enter => []
  | .returned record => match out, job with
    | .signature _, .plain _ => [.invoke record, .finish .acknowledged]
    | _, _ => [.invoke record]
  | .interrupt => [.interrupt]
  | .recover => [.restart]

private def note (b : Bench p) (x : Signer.Input) : IO Unit := do
  let M ← b.shadow.get
  let r := Signer.step p M x
  b.commands.modify (· ++ translate M r.output (← b.job.get) x)
  b.trail.modify (·.push x)
  b.shadow.set r.machine

private def due (faults : IO.Ref (List (Nat × Fault))) : IO (Option Fault) :=
  faults.modifyGet fun fs =>
    ((fs.find? (·.1 == 1)).map (·.2), (fs.filter (·.1 != 1)).map fun (n, f) => (n - 1, f))

/-- For the one logical signer the owner stopped where it stood. The
other owner then recovered and stopped without signing. -/
private def replace (b : Bench p) (d : Disk) (stop : Signer.Input) : IO Unit := do
  b.disk.set (some { d with generation := d.generation + 1 })
  for x in [stop, .recover, .interrupt] do b.note x
  b.owner.set none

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
    match ← due b.faults with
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
      b.replace d (.wrote (.uncertain false))
      return .fenced

private def rowsOf (b : Bench p) (app : Bytes) : IO (Array Row) := do
  return (((← b.rows.get).find? (·.1 == app)).map (·.2)).getD #[]

/-- While a row is being filed, ask the same publisher to publish, to sign
and to read. A publisher that takes one request at a time refuses all three. -/
private def intrude (b : Bench p) : IO Unit := do
  let some (app, k, document) ← b.overlap.modifyGet fun x => (x, none) | return
  let some number ← b.current.get | return
  let some P := (← b.publishers.get)[number]? | return
  let first ← P.publish app k document
  let second ← P.plain [1] document
  let third ← P.recover app k
  b.echo.set <| s!"{published first} {if second == .closed then "closed" else "signed"} " ++
    s!"{if third == .closed then "closed" else "read"}"

private def ledger (b : Bench p) : Ledger where
  view app k := do
    if ← b.blind.modifyGet fun x => (x, false) then throw <| IO.userError "rows unreadable"
    let rows ← b.rowsOf app
    return ⟨rows.size, rows[k]?, rows.back?⟩
  append generation app row := do
    let some d ← b.disk.get | return .uncertain
    if generation ≠ d.generation then return .fenced
    let rows ← b.rowsOf app
    if row.k ≠ rows.size then return .uncertain
    b.intrude
    let put : IO Unit := b.rows.modify fun all =>
      (app, rows.push row) :: all.filter (·.1 != app)
    match ← due b.rowFaults with
    | none =>
      put
      b.commands.modify (· ++ #[.finish .acknowledged, .deliver])
      return .acknowledged
    | some .lostOld =>
      b.commands.modify (·.push (.finish (.uncertain false)))
      return .uncertain
    | some .lostNew =>
      put
      b.commands.modify (·.push (.finish (.uncertain true)))
      return .uncertain
    | some .replaced =>
      b.replace d .interrupt
      return .fenced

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
state must be the state of the replayed signer. -/
def «open» (b : Bench p) : IO String := do
  b.halt
  let number := (← b.publishers.get).size
  let tap x := do if (← b.owner.get) == some number then b.note x
  match ← HistoryPublisher.open b.watch.hashes b.store b.ledger p b.seed tap with
  | .error reply =>
    unless reply == .storageError do
      b.note .recover
      b.note .interrupt
    return s!"error {repr reply}"
  | .ok P =>
    b.note .recover
    P.session.slots.set (← b.trees.get)
    b.publishers.modify (·.push P)
    b.owner.set (some number)
    b.current.set (some number)
    let loaded ← P.shadow.get
    let model ← b.shadow.get
    unless loaded.state.phase.stored == model.state.phase.stored &&
        loaded.state.epoch == model.state.epoch && loaded.work == model.work do
      throw <| IO.userError "loaded state differs from the replayed signer"
    return s!"opened {P.generation} {number}"

private def selected (b : Bench p) : IO (Option (Nat × HistoryPublisher p)) := do
  let some number ← b.current.get | return none
  return some (number, ← requireSome (← b.publishers.get)[number]? "no such publisher")

/-- Keep the trees. A publisher without a machine has closed, and nothing
of it survives. -/
private def settle (b : Bench p) (number : Nat) (P : HistoryPublisher p) : IO Unit := do
  let built ← P.session.slots.get
  b.trees.modify fun known =>
    known ++ built.filter fun k => !known.any (·.slot.val == k.slot.val)
  if (← b.owner.get) == some number && (← P.session.machine.get).isNone then b.halt

/-- A reply that a client saw. One that the signer never heard of is a
submission that the abstract publisher answers from its archive alone. -/
private def answered (b : Bench p) (quiet : Bool) (report : Report) : IO Unit := do
  if quiet then b.commands.modify (·.push (.submit (← b.job.get) .acknowledged))
  b.replies.modify (·.push report)

def publish (b : Bench p) (app : Bytes) (k : Nat) (document : Bytes) : IO String := do
  let some (number, P) ← b.selected | return "closed"
  let mine := (← b.owner.get) == some number
  if mine then b.job.set (.publish app k document)
  let before := (← b.trail.get).size
  let result ← (P.publish app k document).toBaseIO
  b.settle number P
  let quiet := (← b.trail.get).size == before
  match result with
  | .error e => return s!"crashed {e}"
  | .ok r =>
    if mine then
      match r with
      | .package package => b.answered quiet (.published app k package)
      | .conflict => b.answered quiet .conflict
      | .refused => b.answered quiet .refused
      | .exhausted => b.answered quiet .exhausted
      | _ => pure ()
    return published r

def plain (b : Bench p) (context document : Bytes) : IO String := do
  let some (number, P) ← b.selected | return "closed"
  let mine := (← b.owner.get) == some number
  if mine then b.job.set (.plain ⟨context, document⟩)
  let before := (← b.trail.get).size
  let result ← (P.plain context document).toBaseIO
  b.settle number P
  let quiet := (← b.trail.get).size == before
  match result with
  | .error e => return s!"crashed {e}"
  | .ok r =>
    if mine then
      match r with
      | .signature sig => b.answered quiet (.plain sig)
      | .refused => b.answered quiet .refused
      | .exhausted => b.answered quiet .exhausted
      | _ => pure ()
    return signed r

def recover (b : Bench p) (app : Bytes) (k : Nat) : IO String := do
  let some (number, P) ← b.selected | return "closed"
  let mine := (← b.owner.get) == some number
  let note (saved : Option (Bytes × Bytes)) : IO Unit := do
    if mine then
      b.commands.modify (·.push (.read app k))
      b.replies.modify (·.push (.recovered saved))
  let result ← (P.recover app k).toBaseIO
  b.settle number P
  match result with
  | .error e => return s!"crashed {e}"
  | .ok (.row package skip) =>
    note (some (package, skip))
    return s!"row {hex package} {hex skip}"
  | .ok .missing =>
    note none
    return "none"
  | .ok .closed => return "closed"

/-- Spend the next positions without signing, to reach far addresses.
Each round is what an owner does that loses the answer to a reservation
which landed: the burn is stored, the owner stops and the next one
recovers. The rounds run on the pure machine and write storage directly.
No host takes part, so no trees are built. A real owner opens at the end.
The publisher itself has no such operation and no address selector. -/
def skip (b : Bench p) (count : Nat) : IO String := do
  b.owner.set none
  b.job.set (.plain ⟨[], []⟩)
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
  -- The last owner of the rounds stops before the real one opens.
  unless (← b.open).startsWith "opened" do throw <| IO.userError "skip reopen"
  return s!"skipped {count}"

/-- The active child at each level, then the next position of the
deepest active slot. -/
private def frontier : Branch → List Nat
  | .next i => [i]
  | .active i _ child => i :: frontier child

def stored (b : Bench p) : IO String := do
  let d ← requireSome (← b.disk.get) "no record"
  return s!"stored {d.generation} {digits (frontier d.branch)}"

private def parts (r : Row) := (r.k, r.before, r.signature, r.address, r.digest, r.commitment)

private def visible : Report → Bool
  | .refused | .conflict | .exhausted | .plain _ | .published .. | .recovered _ => true
  | _ => false

/-- Replay the run on the two proven machines. The abstract publisher
gets the recorded commands, with SHA3-512 answering from the table of
calls that the provider made. Its replies must be the replies that
clients saw, its archive the stored rows and its branch the stored branch.
The signer machine gets the recorded inputs and must end on that branch
too. `Signer.run` recurses once per input, so this suits test runs. -/
def audit (b : Bench p) : IO String := do
  let d ← requireSome (← b.disk.get) "no record"
  let P ← requireSome (← b.publishers.get).back? "no publisher"
  let table ← b.watch.table.get
  let zero : Signing.Fixed 64 := ⟨List.replicate 64 0, by simp⟩
  let fixed (x : Bytes) : Signing.Fixed 64 := if h : x.length = 64 then ⟨x, h⟩ else zero
  let cfg : Publisher.Config :=
    ⟨p, fixed (ofArray P.session.root.val),
      fun x => fixed (((table.find? (·.1 == x)).map (·.2)).getD [])⟩
  let mut state := Publisher.initial
  let mut reports : Array Report := #[]
  for cmd in ← b.commands.get do
    let (next, report) := Publisher.step cfg state cmd
    state := next
    if visible report then reports := reports.push report
  let signer := Signer.run p Signer.start (← b.trail.get).toList
  let book := state.book
  let checks := [
    ("replies", reports == (← b.replies.get)),
    ("rows", (← b.rows.get).all fun (app, rows) => (book app).map parts == rows.toList.map parts),
    ("branch", state.phase.stored == d.branch),
    ("signer", signer.machine.state.phase.stored == d.branch)]
  let failed := (checks.filter (!·.2)).map (·.1)
  let size := s!"{(← b.commands.get).size} {reports.size}"
  return if failed.isEmpty then s!"audit ok {size}"
    else s!"audit mismatch {" ".intercalate failed} {size}"

end Bench

/-! Reading. -/

/-- One reader and what its shelf holds. The shelf outlives the reader. -/
structure Desk where
  reader : IO.Ref (Option HistoryReader)
  image : IO.Ref (Option Reader.Stored)
  kept : IO.Ref (Array Reader.Evidence)
  writes : IO.Ref Nat
  /-- The next write is not confirmed. The flag says whether it lands. -/
  failing : IO.Ref (Option Bool)

private def Desk.new (image : Option Reader.Stored := none) (kept : Array Reader.Evidence := #[]) :
    IO Desk := do
  return ⟨← IO.mkRef none, ← IO.mkRef image, ← IO.mkRef kept, ← IO.mkRef 0, ← IO.mkRef none⟩

/-- Run a write, or lose its answer. -/
private def Desk.write (d : Desk) (action : IO Unit) : IO Bool := do
  d.writes.modify (· + 1)
  match ← d.failing.modifyGet fun f => (f, none) with
  | none =>
    action
    return true
  | some lands =>
    if lands then action
    return false

deriving instance BEq for Reader.Coverage, Reader.Stored

def Desk.shelf (d : Desk) : Shelf where
  create image := do
    if (← d.image.get).isSome then return false
    d.write (d.image.set (some image))
  save image := do
    let before ← d.image.get
    let confirmed ← d.write (d.image.set (some image))
    -- Even a landed write has not answered yet. The request still owns
    -- the old checkpoint and a competing read must see nothing.
    if let some R ← d.reader.get then
      unless (← R.current).isNone && some (Reader.save R.frame (← R.checkpoint.get)) == before do
        throw <| IO.userError "reader released or moved before the save answered"
    return confirmed
  keep evidence := d.write (d.kept.modify (·.push evidence))

structure Readers where
  watch : Watch
  records : IO.Ref (Array Reader.Record)
  desks : IO.Ref (Array Desk)

namespace Readers

private def record (r : Readers) (s : String) : IO Reader.Record := do
  requireSome (← r.records.get)[← number s]? "no such record"

/-- The number under which the caller registered these bytes. -/
private def name (r : Readers) (x : Reader.Record) : IO String := do
  let some i := (← r.records.get).findIdx? (· == x) | throw <| IO.userError "unknown record"
  return toString i

private def desk (r : Readers) (s : String) : IO Desk := do
  requireSome (← r.desks.get)[← number s]? "no such reader"

private def reader (d : Desk) : IO HistoryReader := do
  requireSome (← d.reader.get) "reader is closed"

private def proof : Option Bytes → String
  | none => "-"
  | some [] => "."
  | some b => hex b

def create (r : Readers) (key app : Bytes) (archive : Bool) : IO String := do
  let d ← Desk.new
  let some R ← HistoryReader.create r.watch.hashes d.shelf key app archive | return "none"
  d.reader.set (some R)
  r.desks.modify (·.push d)
  return s!"reader {(← r.desks.get).size - 1}"

/-- Try to create a second reader on a shelf that already holds one. -/
def again (r : Readers) (d : Desk) (key app : Bytes) (archive : Bool) : IO String := do
  let some R ← HistoryReader.create r.watch.hashes d.shelf key app archive | return "none"
  d.reader.set (some R)
  return "created"

/-- Restart from the shelf under the scope given now. -/
def reopen (r : Readers) (d : Desk) (key app : Bytes) (archive : Bool) : IO String := do
  d.reader.set none
  let image ← requireSome (← d.image.get) "nothing stored"
  let some R ← HistoryReader.reopen r.watch.hashes d.shelf key app archive image | return "none"
  d.reader.set (some R)
  return "reopened"

def receive (d : Desk) (record : Reader.Record) (delivery : Reader.Delivery) : IO String := do
  match ← (← reader d).receive record delivery with
  | .decision out => return verdict out
  | .storageError => return "storage-error"
  | .closed => return "closed"

/-- The head, the coverage and the number of stored records. A closed
reader shows only the last. -/
def state (d : Desk) : IO String := do
  let image := ((← d.image.get).map (·.records.length)).getD 0
  let some R ← d.reader.get | return s!"closed {image}"
  let some c ← R.current | return s!"closed {image}"
  return stateLine R c image

/-! One failed digest call. Run each trial on a fresh copy of the same
reader and shelf. Compare all stored bytes, even for the control just
past the last call. -/

local instance : BEq ByteArray := ⟨fun a b => a.data == b.data⟩
deriving instance BEq for Reader.Evidence, Reader.Endpoint,
  Reader.Entry, Reader.Checkpoint, Reader.Decision, History.Comparison

/-- Count attempts independently of the injected failure, including the
failed call and any later retry. -/
private def countedHashes (inner : Hashes IO) (made : IO.Ref Nat) (fail : Option Nat) :
    IO (Hashes IO) := do
  let hashes ← match fail with
    | none => pure inner
    | some n => Test.failOnce n inner
  let call (digest : ByteArray → IO Digest64) (input : ByteArray) := do
    made.modify (· + 1)
    digest input
  return ⟨call hashes.sha512, call hashes.sha3_512⟩

private def probe [BEq α] (d : Desk) (run : HistoryReader → IO α)
    (extra : Nat → List Nat := fun _ => []) : IO (Nat × α) := do
  let R ← reader d
  let before ← requireSome (← R.current) "reader is closed"
  let image ← d.image.get
  let kept ← d.kept.get
  let trial (fail : Option Nat) := do
    let made ← IO.mkRef 0
    let copy ← Desk.new image kept
    let test := { R with
      hashes := ← countedHashes R.hashes made fail, shelf := copy.shelf
      free := ← IO.mkRef true, checkpoint := ← IO.mkRef before }
    let result ← (run test).toBaseIO
    let count ← made.get
    let checkpoint ← test.checkpoint.get
    let stored ← copy.image.get
    let evidence ← copy.kept.get
    let writes ← copy.writes.get
    match result with
    | .ok out => return some (count, out, checkpoint, stored, evidence, writes, ← test.free.get)
    | .error e =>
      let some n := fail | throw e
      unless e.toString == s!"digest call {n} failed" && count == n + 1 do throw e
      unless writes == 0 && stored == image && evidence == kept && checkpoint == before do
        throw <| IO.userError s!"digest call {n} failed but the reader wrote or moved"
      return none
  let some baseline ← trial none | throw <| IO.userError "no baseline"
  let count := baseline.1
  unless count ≥ 3 do throw <| IO.userError "too few digest calls"
  for n in [0, count / 2, count - 1] ++ extra count do
    if (← trial (some n)).isSome then
      throw <| IO.userError s!"digest call {n} of {count} did not stop the run"
  unless (← trial (some count)) == some baseline do
    throw <| IO.userError "a failure past the last call changed the result or state"
  return (count, baseline.2.1)

private def probeRestart (d : Desk) : IO String := do
  let image ← requireSome (← d.image.get) "nothing stored"
  let scope := image.scope
  -- Pin, genesis, then verification of the first retained record.
  let (count, restored) ← probe d (fun R => do
    let some next ← HistoryReader.reopen R.hashes R.shelf scope.key scope.app scope.archive image
      | throw <| IO.userError "restart refused"
    requireSome (← next.current) "restart closed") (fun _ => [1, 2])
  unless some restored == (← (← reader d).current) do throw <| IO.userError "wrong restart"
  return s!"reopened {count}"

private def probeReceive (d : Desk) (record : Reader.Record) (input : ByteArray) : IO String := do
  let steps := input.size / (← reader d).pin.key.profile.sizes.skip
  -- A successful walk ends with one SHA3-512 per entry. Also fail the
  -- first and middle steps of the walk itself.
  let (count, out) ← probe d (fun R => do
    let .decision out ← R.receive record { bridge := some input }
      | throw <| IO.userError "no decision"
    return out) (fun n => if steps ≥ 3 then [n - steps, n - steps + steps / 2] else [])
  return s!"{verdict out} {count}"

private def probeCompare (d : Desk) (a b : Reader.Record) (input : ByteArray) : IO String := do
  let (count, result) ← probe d fun R => Host.compare R.hashes R.pin a b (some input)
  let (.conflict (some proof), some ev) := result | throw <| IO.userError "expected conflict"
  unless proof == input && ev == ⟨a, b, some (ofArray input)⟩ do
    throw <| IO.userError "wrong conflict evidence"
  return s!"conflict {count}"

end Readers

def main (args : List String) : IO Unit := do
  let [profile, seedHex] := args | throw <| IO.userError "usage: checkHistory PROFILE SEED"
  let code ← number profile
  let p := Profile.ofByte (← if h : code < 256 then pure (⟨code, h⟩ : Fin 256)
    else throw <| IO.userError "profile")
  let seed ← requireSome (digest? (toArray (← bytes seedHex))) "master seed length"
  let watch : Watch :=
    ⟨← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef false, ← IO.mkRef none, ← IO.mkRef false⟩
  let b : Bench p := {
    seed, watch, disk := ← IO.mkRef none, rows := ← IO.mkRef []
    faults := ← IO.mkRef [], rowFaults := ← IO.mkRef [], blind := ← IO.mkRef false
    overlap := ← IO.mkRef none, echo := ← IO.mkRef ""
    trail := ← IO.mkRef #[], shadow := ← IO.mkRef Signer.start
    commands := ← IO.mkRef #[], replies := ← IO.mkRef #[], job := ← IO.mkRef (.plain ⟨[], []⟩)
    publishers := ← IO.mkRef #[], owner := ← IO.mkRef none, current := ← IO.mkRef none
    trees := ← IO.mkRef [] }
  let r : Readers := ⟨watch, ← IO.mkRef #[], ← IO.mkRef #[]⟩
  let hashes := watch.hashes
  let fault (kind : String) : IO Fault := match kind with
    | "old" => pure .lostOld
    | "new" => pure .lostNew
    | "owner" => pure .replaced
    | _ => throw <| IO.userError "unknown fault"
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut last := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := line.trim.splitOn " "
    -- `hashed` asks about the command before it.
    unless words.head? == some "hashed" do watch.seen.set #[]
    let answer ← match words with
      | ["generate"] => do
        watch.recording.set true
        -- `Host.generate`, keeping the root's trees for the first owner. A
        -- session signs only if the trees that it holds give the stored key.
        let inst ← V3.Instance.derive hashes p seed
        let keys ← inst.slotKeys hashes (V3.rootSlot p)
        let key : TrustedKey := ⟨p, ofArray inst.id.val, keys.descriptor⟩
        let root ← requireSome key.encode "root encoding"
        unless ← b.store.create root do throw <| IO.userError "record exists"
        b.trees.set [keys]
        pure s!"key {hex root}"
      | ["open"] => b.open
      | ["use", n] => do
        b.current.set (some (← number n))
        pure "using"
      | ["crash"] => do
        b.current.set none
        b.halt
        pure "crashed"
      | ["publish", app, k, document] => do b.publish (← bytes app) (← number k) (← bytes document)
      | ["plain", context, document] => do b.plain (← bytes context) (← bytes document)
      | ["recover", app, k] => do b.recover (← bytes app) (← number k)
      | ["race", "publisher", app, count] => do
        -- Two threads read at once. Refusals are expected. Afterwards the
        -- publisher must still answer.
        let some (_, P) ← b.selected | throw <| IO.userError "no publisher"
        let app ← bytes app
        let count ← number count
        let loop : IO Nat := do
          let mut refused := 0
          for _ in [0:count] do
            if (← P.recover app 0) == .closed then refused := refused + 1
          return refused
        let first ← IO.asTask (prio := .dedicated) loop
        let second ← IO.asTask (prio := .dedicated) loop
        let refused := (← IO.ofExcept first.get) + (← IO.ofExcept second.get)
        let after := if (← P.recover app 0) == .closed then "closed" else "open"
        pure s!"raced {refused} {after}"
      | ["race", "reader", n, name, count] => do
        -- One thread offers a record, the other reads the checkpoint.
        let R ← Readers.reader (← r.desk n)
        let record ← r.record name
        let count ← number count
        let offer : IO Nat := do
          let mut refused := 0
          for _ in [0:count] do
            if (← R.receive record) matches .closed then refused := refused + 1
          return refused
        let look : IO Nat := do
          let mut refused := 0
          for _ in [0:count] do
            if (← R.current).isNone then refused := refused + 1
          return refused
        let first ← IO.asTask (prio := .dedicated) offer
        let second ← IO.asTask (prio := .dedicated) look
        let refused := (← IO.ofExcept first.get) + (← IO.ofExcept second.get)
        pure s!"raced {refused} {if (← R.current).isSome then "open" else "closed"}"
      | ["overlap", app, k, document] => do
        b.overlap.set (some (← bytes app, ← number k, ← bytes document))
        pure "armed"
      | ["echo"] => b.echo.get
      | ["trip", frame] => do
        watch.trip.set (some (toArray (← bytes frame)))
        pure "armed"
      | ["spoil", "verification"] => do
        watch.spoilCheck.set true
        pure "armed"
      | ["lose", "view"] => do
        b.blind.set true
        pure "armed"
      | ["lose", "row", kind, n] => do
        b.rowFaults.modify (((← number n), ← fault kind) :: ·)
        pure "armed"
      | ["lose", kind, n] => do
        b.faults.modify (((← number n), ← fault kind) :: ·)
        pure "armed"
      | ["skip", n] => do b.skip (← number n)
      | ["stored"] => b.stored
      | ["audit"] => b.audit
      | ["record", document, package] => do
        r.records.modify (·.push (.ofBytes (← bytes document) (← bytes package)))
        pure s!"record {(← r.records.get).size - 1}"
      | ["reader", key, app, archive] => do r.create (← bytes key) (← bytes app) (archive == "1")
      | ["reopen", n, key, app, archive] => do
        r.reopen (← r.desk n) (← bytes key) (← bytes app) (archive == "1")
      | ["receive", n, record, proof, flags] => do
        Readers.receive (← r.desk n) (← r.record record)
          ⟨← bridge proof, flags.contains 'a', flags.contains 'f'⟩
      | ["state", n] => do Readers.state (← r.desk n)
      | ["digests", "restart", n] => do Readers.probeRestart (← r.desk n)
      | ["digests", "receive", n, record, proof] => do
        Readers.probeReceive (← r.desk n) (← r.record record) (toArray (← bytes proof))
      | ["digests", "compare", n, left, right, proof] => do
        Readers.probeCompare (← r.desk n) (← r.record left) (← r.record right)
          (toArray (← bytes proof))
      | ["again", n, key, app, archive] => do
        r.again (← r.desk n) (← bytes key) (← bytes app) (archive == "1")
      | ["fail", n, kind] => do
        (← r.desk n).failing.set (some (kind == "landed"))
        pure "armed"
      | ["evidence", n] => do
        let kept ← (← r.desk n).kept.get
        let tuples ← kept.toList.mapM fun e => do
          pure s!" {← r.name e.first}:{← r.name e.second}:{Readers.proof e.bridge}"
        pure s!"evidence{String.join tuples}"
      | ["compare", key, app, left, right, proof] => do
        let some pin ← History.pin hashes (← bytes key) (← bytes app)
          | throw <| IO.userError "public key"
        let (result, evidence) ←
          compare hashes pin (← r.record left) (← r.record right) (← bridge proof)
        match result, evidence with
        | .agree, _ => pure "agree"
        | .inconclusive, _ => pure "inconclusive"
        | .conflict _, some e =>
          pure s!"conflict {← r.name e.first}:{← r.name e.second}:{Readers.proof e.bridge}"
        | .conflict _, none => throw <| IO.userError "conflict without evidence"
      | ["verify", key, context, document, signature] => do
        match ← V3.verify hashes (← bytes key) (← bytes context) (← bytes document)
          (← bytes signature) with
        | some address => pure s!"address {digits address}"
        | none => pure "invalid"
      | ["randomized", random, body] => do
        pure (hex (History.randomized (← bytes random) (← bytes body)))
      | ["hashed", needle] => do
        let needle := toArray (← bytes needle)
        pure s!"hashed {((← watch.seen.get).filter (found · needle)).size} of {last}"
      | _ => throw <| IO.userError s!"unknown command {line}"
    unless words.head? == some "hashed" do last := (← watch.seen.get).size
    out.putStrLn s!"{last} {answer}"
    out.flush
