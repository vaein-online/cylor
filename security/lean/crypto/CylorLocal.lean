/-
Single-process Linux research adapter for the v3 signer and revision 2.
One exclusive lock for the entire session, one complete image per write.
Restoring a snapshot can reuse a signing position or erase a checkpoint.
-/
import CylorHistory
import CylorOpenSSL
import TreeJobs

namespace Cylor.Local

open Cylor.Crypto Cylor.Wire Cylor.Host
open Allocator (Branch)
open Publisher (Row)

@[extern "cylor_local_lock"]
private opaque lock (path : @& String) (create : Bool) : IO UInt32
@[extern "cylor_local_close"]
private opaque release (dir : UInt32) : IO Unit
@[extern "cylor_local_read"]
private opaque readImage (dir : UInt32) : IO ByteArray
@[extern "cylor_local_stage"]
private opaque stage (dir : UInt32) (bytes : @& ByteArray) : IO Unit
@[extern "cylor_local_install"]
private opaque install (dir : UInt32) : IO Unit

/-- The bench can wait for a process kill on either side of each commit. -/
abbrev Boundary := String → IO Unit

private structure Disk where
  dir : UInt32
  boundary : Boundary
  live : IO.Ref Bool

private def withDisk (path : System.FilePath) (create : Bool) (boundary : Boundary)
    (run : Disk → IO Unit) : IO Unit := do
  let live ← IO.mkRef true
  let dir ← lock path.toString create
  try run ⟨dir, boundary, live⟩
  finally
    live.set false
    release dir

/-- The checksum detects accidental damage. It cannot authenticate a store
or distinguish two valid images taken at different times. -/
private def load (d : Disk) (scope : Bytes) (read : Wire.Reader α) : IO α := do
  let bytes ← readImage d.dir
  let body := bytes.extract 64 bytes.size
  unless (← openSSL.sha3_512 body).val.data == (bytes.extract 0 64).data do
    throw <| IO.userError "damaged store image"
  let some (held, rest) := readField (ofArray body) | throw <| IO.userError "missing scope"
  unless held == scope do throw <| IO.userError "wrong store, revision, key or policy"
  let some image := finish read rest | throw <| IO.userError "invalid store image"
  return image

/-- Only the synchronous owner uses the image. Any exception stops that
owner, including when the rename landed but sync did not answer. -/
private def save (d : Disk) (scope payload : Bytes) (event : String) : IO Unit := do
  unless ← d.live.get do throw <| IO.userError "closed store"
  try
    let body := toArray (B scope ++ payload)
    stage d.dir ((← openSSL.sha3_512 body).val ++ body)
    d.boundary ("before-" ++ event)
    install d.dir
    d.boundary event
  catch e =>
    d.live.set false
    throw e

private def putList (put : α → Bytes) (xs : List α) := be 8 xs.length ++ xs.flatMap put

private def getList (read : Wire.Reader α) : Wire.Reader (List α) := fun input => do
  let (count, rest) ← readUInt .u64 input
  readMany read count rest

/-! The branch, generation and every application's rows share the same lock. -/

private structure Book where
  generation : Nat
  branch : Branch
  rows : List (Bytes × Row)

private def putBranch : Branch → Bytes
  | .next n => 0 :: be 4 n
  | .active _ cert child => 1 :: (cert ++ putBranch child)

-- A child certificate carries its own digit. The final counter may equal width.
private def getBranch (p : Profile) : Nat → Wire.Reader Branch
  | 0 => fun _ => none
  | depth + 1 => fun input => do
    match input with
    | 0 :: xs =>
      let (n, rest) ← readUInt .u32 xs
      guard (n ≤ p.width)
      return (.next n, rest)
    | 1 :: xs =>
      let (cert, tail) ← readBytes (childRecord p).size xs
      let child ← (childRecord p).decode cert
      let (branch, rest) ← getBranch p depth tail
      return (.active child.position cert branch, rest)
    | _ => none

private def putBook (b : Book) : Bytes :=
  be 8 b.generation ++ putBranch b.branch ++
    putList (fun (app, r) => B app ++ r.package ++ r.skip ++ r.commitment) b.rows

private def getRow (p : Profile) : Wire.Reader (Bytes × Row) := fun input => do
  let (app, a) ← readField input
  let (package, b) ← (historyPackage p).read a
  let (skip, c) ← (skipEntry p).read b
  guard (package.sig.address == skip.address)
  let (commitment, rest) ← readBytes 64 c
  return ((app, ⟨package.index, package.before, (signature p).put package.sig,
    skip.address, skip.digest, commitment⟩), rest)

private def getBook (p : Profile) : Wire.Reader Book := fun input => do
  let (generation, a) ← readUInt .u64 input
  let (branch, b) ← getBranch p p.depth a
  let (rows, rest) ← getList (getRow p) b
  return (⟨generation, branch, rows⟩, rest)

private structure PublisherFile where
  disk : Disk
  key : Bytes
  image : IO.Ref (Option Book)

private def publisherScope (key : Bytes) :=
  F (ofArray "local-publisher-v2".toUTF8) [key]

private def PublisherFile.write (f : PublisherFile) (book : Book) (event : String) : IO Unit := do
  if book.generation ≥ 2^64 then throw <| IO.userError "generation exhausted"
  save f.disk (publisherScope f.key) (putBook book) event
  f.image.set (some book)

private def PublisherFile.current (f : PublisherFile) : IO Book := do
  unless ← f.disk.live.get do throw <| IO.userError "closed store"
  let some b ← f.image.get | throw <| IO.userError "missing publisher"
  return b

private def PublisherFile.store (f : PublisherFile) (p : Profile) : Store where
  create key := do
    if key != f.key || (← f.image.get).isSome then return false
    f.write ⟨0, .next 0, []⟩ "created"
    return true
  acquire := do
    let b ← f.current
    let generation := b.generation + 1
    f.write { b with generation } "acquired"
    return some ⟨generation, f.key, b.branch⟩
  owns generation := do return (← f.current).generation == generation
  commit generation expected next := do
    let b ← f.current
    if generation != b.generation then return .fenced
    if expected != b.branch then return .uncertain
    let depth := (Allocator.certificates next).length
    let event := if depth > (Allocator.certificates expected).length then "activated"
      else if depth + 1 == p.depth then "reserved" else "parent-reserved"
    f.write { b with branch := next } event
    return .acknowledged

private def Book.rowsFor (b : Book) (app : Bytes) :=
  b.rows.filterMap fun (a, r) => if a == app then some r else none

private def PublisherFile.ledger (f : PublisherFile) : Ledger where
  view app k := do return Publisher.View.of ((← f.current).rowsFor app) k
  append generation app row := do
    let b ← f.current
    if generation != b.generation then return .fenced
    if row.k != (b.rowsFor app).length then return .uncertain
    f.write { b with rows := b.rows ++ [(app, row)] } "published"
    return .acknowledged

inductive PublisherMode where
  | create
  | reopen (expectedKey : Bytes)

/-- The publisher alone selects how to build trees. Providers with
stateful test hooks and other users of Host.Session stay serial. -/
structure Trees (p : Profile) where
  root : V3.Instance p → IO (Option V3.Root)
  slot : V3.Instance p → V3.Slot p → IO (V3.SlotKeys p)

def scheduled (p : Profile) (jobs : Xmss.Schedule IO) : Trees p where
  root inst := inst.rootUsing openSSL jobs
  slot inst := inst.slotKeysUsing openSSL jobs (fun _ => id)

/-- The actual parallel publisher's two entry points. With the normal
provider and task contracts, any successful result is the serial one. -/
theorem scheduled_root {p : Profile} (tasks : Xmss.TaskResults) {hashes : Hashes Id}
    (same : ThrowsOrAnswers (ε := IO.Error) (σ := IO.RealWorld) openSSL hashes)
    (inst : V3.Instance p) :
    (throwing IO.Error IO.RealWorld).rel
      ((scheduled p (Xmss.fourWay (height p.width))).root inst) (inst.root hashes) :=
  V3.Instance.rootUsing_related _ (throwing_providers same) (Xmss.fourWay_sound _ tasks) inst

theorem scheduled_slot {p : Profile} (tasks : Xmss.TaskResults) {hashes : Hashes Id}
    (same : ThrowsOrAnswers (ε := IO.Error) (σ := IO.RealWorld) openSSL hashes)
    (inst : V3.Instance p) (slot : V3.Slot p) :
    (throwing IO.Error IO.RealWorld).rel
      ((scheduled p (Xmss.fourWay (height p.width))).slot inst slot) (inst.slotKeys hashes slot) :=
  V3.Instance.slotKeysUsing_related _ (throwing_providers same)
    (Xmss.fourWay_sound _ tasks) inst slot

/-- Keep the publisher and all requests inside this synchronous callback.
Creation generates the key. Restart always requires the exact public key. -/
def withPublisher (path : System.FilePath) (mode : PublisherMode) (p : Profile)
    (seed : Digest64) (boundary : Boundary) (run : HistoryPublisher p → IO Unit)
    (tap : Signer.Input → IO Unit := fun _ => pure ())
    (trees : Trees p := scheduled p Xmss.serial) : IO Unit :=
  withDisk path (mode matches .create) boundary fun disk => do
    let (key, image) ← match mode with
      | .create => do
        let some root ← trees.root (← V3.Instance.derive openSSL p seed) | throw <| IO.userError "key generation"
        pure (root.bytes, none)
      | .reopen key => do
        let book ← load disk (publisherScope key) (getBook p)
        pure (key, some book)
    let f : PublisherFile := ⟨disk, key, ← IO.mkRef image⟩
    let store := f.store p
    if image.isNone then
      unless ← store.create key do throw <| IO.userError "publisher exists"
    let .ok publisher ← HistoryPublisher.open openSSL store f.ledger p seed tap
      | throw <| IO.userError "publisher open failed, check seed and profile"
    let session := publisher.session
    run { publisher with session := { session with buildSlot := trees.slot session.inst } }

/-! Only signed records, coverage and conflict evidence survive. The
reader rebuilds the head by verifying the retained records on every open. -/

private def putRecord (r : Reader.Record) := B r.document ++ B r.package

private def getRecord : Wire.Reader Reader.Record := fun input => do
  let (doc, a) ← readField input
  let (package, rest) ← readField a
  return (.ofBytes doc package, rest)

private def putOption (put : α → Bytes) : Option α → Bytes
  | none => [0]
  | some x => 1 :: put x

private def getOption (read : Wire.Reader α) : Wire.Reader (Option α)
  | 0 :: rest => some (none, rest)
  | 1 :: tail => do
    let (x, rest) ← read tail
    return (some x, rest)
  | _ => none

private def putEvidence (e : Reader.Evidence) :=
  putRecord e.first ++ putRecord e.second ++ putOption B e.bridge

private def getEvidence : Wire.Reader Reader.Evidence := fun input => do
  let (first, a) ← getRecord input
  let (second, b) ← getRecord a
  let (bridge, rest) ← getOption readField b
  return (⟨first, second, bridge⟩, rest)

private def readerScope (s : Reader.Scope) :=
  F (ofArray "local-reader-v2".toUTF8) [s.key, s.app, [if s.archive then 1 else 0]]

private structure Archive where
  stored : Reader.Stored
  conflicts : List Reader.Evidence

private def putArchive (a : Archive) :=
  putOption (be 48) a.stored.adoptedAt ++
    putList (fun (i, j) => be 48 i ++ be 48 j) a.stored.skipped ++
    putList putRecord a.stored.records ++ putList putEvidence a.conflicts

private def getArchive (scope : Reader.Scope) : Wire.Reader Archive := fun input => do
  let (adopted, a) ← getOption (readUInt .u384) input
  let index := Codec.uint .u384
  let (skipped, b) ← getList (index.pair index).read a
  let (records, c) ← getList getRecord b
  let (conflicts, rest) ← getList getEvidence c
  return (⟨⟨⟨adopted, skipped⟩, scope, records⟩, conflicts⟩, rest)

inductive ReaderMode where
  | create | reopen

/-- The second argument of the callback reads the exact evidence in
insertion order. As for a publisher, all use is inside the callback. -/
def withReader (path : System.FilePath) (mode : ReaderMode) (scope : Reader.Scope)
    (boundary : Boundary) (run : HistoryReader → IO (List Reader.Evidence) → IO Unit) :
    IO Unit :=
  withDisk path (mode matches .create) boundary fun disk => do
    let identity := readerScope scope
    let initial ← match mode with
      | .create => pure none
      | .reopen => some <$> load disk identity (getArchive scope)
    let image ← IO.mkRef initial
    let current : IO Archive := do
      let some a ← image.get | throw <| IO.userError "missing reader"
      return a
    let write (a : Archive) (event : String) : IO Bool := do
      if a.stored.scope != scope then return false
      save disk identity (putArchive a) event
      image.set (some a)
      return true
    let shelf : Shelf := {
      create := fun s => do
        if (← image.get).isSome then return false
        write ⟨s, []⟩ "created"
      save := fun s => do write { (← current) with stored := s } "checkpoint"
      keep := fun e => do
        let a ← current
        write { a with conflicts := a.conflicts ++ [e] } "evidence" }
    let some reader ← (match initial with
      | none => HistoryReader.create openSSL shelf scope.key scope.app scope.archive
      | some a => HistoryReader.reopen openSSL shelf scope.key scope.app scope.archive a.stored)
      | throw <| IO.userError "reader open failed"
    run reader (do return (← current).conflicts)

end Cylor.Local
