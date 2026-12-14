/-
Opt-in native index benchmark. Keep the timed path separate from the
inspection of shared objects. No signatures, framing, receipts or I/O in
the loop. The queries and starting index are built before the timer.
-/
import Cylor.OrderedActions

open Cylor Cylor.Crypto.V3.Actions Cylor.ActionIndex

private abbrev Set := Std.HashSet Bytes
private abbrev Map := Std.HashMap Bytes Bytes

private def query (ordered : Bool) (i : Nat) : Action :=
  let key := if ordered then be 16 i else be 8 (i * 0x9e3779b97f4a7c15) ++ be 8 i
  ⟨key, be 32 i⟩

-- Count an exact repeat as one hit. A wrong first body fails the batch.
private def hashSet (s : Set) (a : Action) : Bool × Set :=
  s.containsThenInsert a.identifier

private def hashMap (s : Map) (a : Action) : Bool × Map :=
  match Classified.binding a.identifier s with
  | none => (false, s.insert a.identifier a.body)
  | some b => (decide (a.body = b), s)

private def treeSet (s : Index Unit) (a : Action) : Bool × Index Unit :=
  let (old, next) := s.install a.identifier ()
  (old.isSome, next)

private def treeMap (s : Index Bytes) (a : Action) : Bool × Index Bytes :=
  let (old, next) := s.install a.identifier a.body
  (match old with | none => false | some b => decide (a.body = b), next)

variable {α : Type}

private def populate (empty : α) (step : α → Action → Bool × α) (keys : Array Action) :=
  keys.foldl (fun s a => (step s a).2) empty

-- Retain the whole sequence through the end of the timed loop when
-- requested. Otherwise the input can be consumed at every step.
@[noinline] private def batch (step : α → Action → Bool × α) (size : α → Nat)
    (initial : α) (n : Nat) (queries : Array Action) (hit save : Bool) : IO Nat := do
  let mut saved := Array.mkEmpty queries.size
  let mut current := initial
  let mut hits := 0
  let start ← IO.monoNanosNow
  for a in queries do
    if save then saved := saved.push current
    let (used, next) := step current a
    hits := hits + used.toNat
    current := next
  let elapsed := (← IO.monoNanosNow) - start
  unless hits == (if hit then queries.size else 0) && size current == n + queries.size - hits do
    throw (IO.userError "incorrect hits or final size")
  if save then
    unless saved.size == queries.size && (saved[0]?.map size) == some n do
      throw (IO.userError "changed checkpoint")
  return elapsed

-- Construct a private index inside each sample. The median loop must not
-- keep a reference to the starting table in the unshared case.
@[noinline] private def sample (empty : α) (step : α → Action → Bool × α) (size : α → Nat)
    (keys queries : Array Action) (hit save : Bool) : IO Nat :=
  batch step size (populate empty step keys) keys.size queries hit save

private def median (run : IO Nat) (count : Nat) : IO Nat := do
  let mut times := []
  for _ in [:7] do times := (← run) :: times
  return (times.mergeSort)[3]! / count

-- Requested container bytes on 64-bit Lean 4.15. Inspect pointer identity
-- only in this executable, with all versions live. Count each object once.
private structure Space where
  seen : Std.HashSet USize := ∅
  bytes : Nat := 0

private unsafe def Space.add (s : Space) (obj : α) (bytes : Nat) : Space :=
  let ⟨seen, total⟩ := s
  let (found, seen) := seen.containsThenInsert (ptrAddrUnsafe obj)
  ⟨seen, total + if found then 0 else bytes⟩

private unsafe def treeSpace {β : Type} (s : Space) (t : Tree β) : Space :=
  match t with
  | .empty => s
  | .two l _ _ r =>
    if s.seen.contains (ptrAddrUnsafe t) then s
    else treeSpace (treeSpace (s.add t 40) l) r
  | .three l _ _ m _ _ r =>
    if s.seen.contains (ptrAddrUnsafe t) then s
    else treeSpace (treeSpace (treeSpace (s.add t 64) l) m) r

private unsafe def bucketSpace {β : Type} (s : Space)
    (bucket : Std.DHashMap.Internal.AssocList Bytes (fun _ => β)) : Space :=
  match bucket with
  | .nil => s
  | .cons _ _ tail =>
    if s.seen.contains (ptrAddrUnsafe bucket) then s
    else bucketSpace (s.add bucket 32) tail

private unsafe def hashSpace {β : Type} (s : Space) (table : Std.HashMap Bytes β) : Space :=
  let raw := table.inner.val
  let s := s.add raw 24
  if s.seen.contains (ptrAddrUnsafe raw.buckets) then s
  else raw.buckets.foldl bucketSpace (s.add raw.buckets (24 + 8 * raw.buckets.size))

-- Extra live bytes compared to retaining only the final version, including
-- one pointer per checkpoint in the preallocated array of saved roots.
private unsafe def storage (visit : Space → α → Space) (step : α → Action → Bool × α)
    (initial : α) (queries : Array Action) : Nat := Id.run do
  let mut current := initial
  let mut saved := Array.mkEmpty queries.size
  for a in queries do
    saved := saved.push current
    current := (step current a).2
  let last := visit {} current
  let total := saved.foldl visit last
  return 8 + (total.bytes - last.bytes) / queries.size

private unsafe def report (name : String) (empty : α) (step : α → Action → Bool × α)
    (size : α → Nat) (visit : Space → α → Space) (keys fresh recent old : Array Action) :
    IO Unit := do
  let initial := populate empty step keys
  let live := (visit {} initial).bytes
  let extra := storage visit step initial fresh
  let repeatExtra := storage visit step initial old
  IO.println s!"{name} live bytes {live}, extra bytes/checkpoint fresh {extra} repeat {repeatExtra}"
  for save in [false, true] do
    let mut row := #[]
    for (queries, hit) in [(fresh, false), (recent, true), (old, true)] do
      row := row.push (← median (sample empty step size keys queries hit save) queries.size)
    IO.println s!"  save={save} ns/op new recent old {row}"

-- Independently check the constructor counter against the distinct live
-- nodes of a chain of updates. Revisit each root after building the last.
private unsafe def checkRoots (keys fresh : Array Action) : IO Unit := do
  let initial := populate .empty treeMap keys
  let mut current := initial
  let mut saved := #[initial]
  let mut nodes := (treeSpace {} initial.root).seen.size
  for a in fresh do
    let work := current.root.run a.identifier (some a.body)
    nodes := nodes + work.nodes
    current := (treeMap current a).2
    saved := saved.push current
  let live := saved.foldl (fun s x => treeSpace s x.root) {}
  unless live.seen.size == nodes do throw (IO.userError "unexpected tree sharing")
  for h : i in [:fresh.size] do
    let a := fresh[i]
    let some before := saved[i]? | throw (IO.userError "missing earlier root")
    let some after := saved[i+1]? | throw (IO.userError "missing later root")
    unless (before.lookup a.identifier).isNone && after.lookup a.identifier == some a.body do
      throw (IO.userError "incorrect checkpoint lookup")

unsafe def main : IO Unit := do
  for ordered in [false, true] do
    for n in [256, 4096, 65536] do
      IO.println s!"keys={n} ordered={ordered}"
      let keys := (Array.range n).map (query ordered)
      let fresh := (Array.range 128).map fun i => query ordered (n + i)
      let recent := mkArray 128 (query ordered (n - 1))
      let old := mkArray 128 (query ordered 0)
      checkRoots keys fresh
      report "hash set" ∅ hashSet Std.HashSet.size (fun s x => hashSpace s x.inner)
        keys fresh recent old
      report "tree set" .empty treeSet (fun s => s.root.size) (fun s x => treeSpace s x.root)
        keys fresh recent old
      report "hash map" ∅ hashMap Std.HashMap.size hashSpace keys fresh recent old
      report "tree map" .empty treeMap (fun s => s.root.size) (fun s x => treeSpace s x.root)
        keys fresh recent old
