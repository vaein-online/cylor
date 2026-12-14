/-
Opt-in native benchmark for the two consumed sets in Actions.
No verification, transaction construction, receipt history or I/O in the timed loop.
-/
import Cylor.ActionEquivalence

open Cylor Cylor.Crypto.V3.Actions

-- A mixed first word so most misses differ early, and a unique second word.
private def key (i : Nat) : Bytes :=
  be 8 (i * 0x9e3779b97f4a7c15) ++ be 8 i

private abbrev Index := Std.HashSet Bytes

private def populate (keys : List Bytes) : Index :=
  keys.foldl (fun s k => s.insert k) ∅

-- Carry the returned set forward. No second reference to the input is
-- needed, so the index can reuse its array between first uses.
@[specialize] private def batch {α : Type} (consume : α → Bytes → Bool × α)
    (size : α → Nat) (initial : α) (queries : Array Bytes) (repeatKey : Bool) : IO Nat := do
  let expected := size initial + (if repeatKey then 0 else queries.size)
  let mut current := initial
  let mut hits := 0
  let start ← IO.monoNanosNow
  for q in queries do
    let (used, next) := consume current q
    hits := hits + used.toNat
    current := next
  let elapsed := (← IO.monoNanosNow) - start
  unless size current == expected && hits == (if repeatKey then queries.size else 0) do
    throw (IO.userError "unexpected consumption result")
  return elapsed

-- Build a private index per sample outside the timer. Keep the build
-- inside the call so the sampling loop cannot capture a shared table.
@[noinline] private def indexBatch (keys : List Bytes) (queries : Array Bytes)
    (repeatKey : Bool) : IO Nat := do
  batch Std.HashSet.containsThenInsert Std.HashSet.size (populate keys) queries repeatKey

-- A different workload. Each first use starts a new branch at the
-- same checkpoint, then discards that branch.
private def shared (saved : Index) (queries : Array Bytes) : IO Nat := do
  let mut added := 0
  let start ← IO.monoNanosNow
  for q in queries do
    let (used, branch) := saved.containsThenInsert q
    if !used && branch.size == saved.size + 1 then added := added + 1
  let elapsed := (← IO.monoNanosNow) - start
  unless added == queries.size do throw (IO.userError "checkpoint changed")
  return elapsed

private def median (run : IO Nat) (count : Nat) : IO Nat := do
  let mut times := []
  for _ in [:7] do
    times := (← run) :: times
  return (times.mergeSort)[3]! / count

private def report (n : Nat) : IO Unit := do
  let keys := (List.range n).map key
  let ids := keys.reverse
  let saved := populate keys
  let buckets := saved.inner.inner.val.buckets.size
  -- Requested object bytes for the two containers on 64-bit Lean 4.15.
  -- Both also retain the same 16 List.cons cells per key.
  let listBytes := 24 * n
  let indexBytes := 48 + 8 * buckets + 32 * n
  IO.println s!"{n} keys, {buckets} buckets, list/index container bytes {listBytes}/{indexBytes}"
  let fresh := (Array.range 128).map fun i => key (n + i)
  for (name, queries, repeatKey) in [("new", fresh, false),
      ("latest", mkArray 128 (key (n - 1)), true), ("oldest", mkArray 128 (key 0), true)] do
    let list ← median (batch ListSnapshot.consume List.length ids queries repeatKey) queries.size
    let index ← median (indexBatch keys queries repeatKey) queries.size
    IO.println s!"  {name} list/index ns per operation {list}/{index}"
  IO.println s!"  new from shared checkpoint, index ns per operation {← median (shared saved fresh) fresh.size}"

def main : IO Unit := do
  for n in [256, 4096, 65536] do report n
