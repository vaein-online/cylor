/-
Cylor §3. Read repeated fields or digits from the input, and check the
canonical marker, lengths and field count of a complete F frame.
-/
import Cylor.Wire

namespace Cylor.Wire

/-- Allocate only for elements actually read. A count in the input never
sets a buffer size. Every use below consumes at least four bytes per item. -/
private def gather (read : Reader α) : Nat → Bytes → List α → Option (List α × Bytes)
  | 0, input, acc => some (acc.reverse, input)
  | n+1, input, acc =>
    match read input with
    | none => none
    | some (x, next) => gather read n next (x :: acc)

def readMany (read : Reader α) (count : Nat) (input : Bytes) :=
  gather read count input []

private theorem gathered (read : Reader α) (count input acc) :
    gather read count input acc =
    (readMany read count input).map (fun p => (acc.reverse ++ p.1, p.2)) := by
  unfold readMany
  induction count generalizing input acc with
  | zero => simp [gather]
  | succ n ih =>
    simp only [gather]
    cases read input with
    | none => rfl
    | some pair =>
      obtain ⟨x, rest⟩ := pair
      dsimp only
      rw [ih rest (x :: acc), ih rest [x]]
      simp [Option.map_map, Function.comp_def]

/-- Lift a one-element parsing theorem to the matching repeated encoding.
A successful prefix parse also determines the exact suffix. -/
theorem many_iff {read : Reader α} {ok : α → Prop} {put : α → Bytes}
    {encode : List α → Bytes}
    (single : ∀ {input x rest}, read input = some (x, rest) ↔
      ok x ∧ input = put x ++ rest)
    (empty : encode [] = []) (cons : ∀ x xs, encode (x :: xs) = put x ++ encode xs)
    {count input xs rest} :
    readMany read count input = some (xs, rest) ↔
    xs.length = count ∧ (∀ x ∈ xs, ok x) ∧ input = encode xs ++ rest := by
  induction count generalizing input xs with
  | zero =>
    cases xs <;> simp [readMany, gather, empty]
  | succ n ih =>
    have unfoldOne :
        readMany read (n+1) input = (read input).bind (fun p =>
          (readMany read n p.2).map fun tail => (p.1 :: tail.1, tail.2)) := by
      simp only [readMany, gather]
      cases read input with
      | none => rfl
      | some pair =>
        obtain ⟨x, tail⟩ := pair
        exact gathered read n tail [x]
    rw [unfoldOne]
    simp only [Option.bind_eq_some, Option.map_eq_some', Prod.exists,
      Prod.mk.injEq, single]
    cases xs with
    | nil => simp
    | cons x xs =>
      constructor
      · rintro ⟨y, t, ⟨good, rfl⟩, ys, _, parsed, eq, rfl⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain ⟨len, oks, rfl⟩ := ih.mp parsed
        simpa [cons, len, good, List.append_assoc] using oks
      · rintro ⟨len, oks, rfl⟩
        simp only [List.length_cons, Nat.succ.injEq] at len
        rw [cons, List.append_assoc]
        exact ⟨x, encode xs ++ rest, ⟨oks x (by simp), rfl⟩, xs, rest,
          ih.mpr ⟨len, fun i hi => oks i (List.mem_cons_of_mem _ hi), rfl⟩, rfl, rfl⟩

theorem fields_iff {count input xs rest} :
    readMany readField count input = some (xs, rest) ↔
    xs.length = count ∧ (∀ x ∈ xs, Fits x) ∧ input = fields xs ++ rest :=
  many_iff (put := B) readField_iff rfl (fun _ _ => rfl)

def encodeFrame (label : Bytes) (xs : List Bytes) : Option Bytes :=
  if Fits label ∧ xs.length < 256 ^ 4 ∧ (∀ x ∈ xs, Fits x) then
    some (F label xs)
  else none

/-- Parse only the generic frame. The caller selects the required label,
arity and field meanings for the protocol operation. -/
def decodeFrame (input : Bytes) : Option (Bytes × List Bytes) := do
  let (tag, a) ← readField input
  if tag ≠ marker then none else
    let (label, b) ← readField a
    let (count, c) ← readUInt .u32 b
    let xs ← finish (readMany readField count) c
    return (label, xs)

theorem frame_iff {label xs input} :
    decodeFrame input = some (label, xs) ↔ encodeFrame label xs = some input := by
  simp only [decodeFrame, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    readField_iff, readUInt_iff, finish_iff, fields_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, ite_not, Option.ite_none_right_eq_some,
    encodeFrame]
  constructor
  · rintro ⟨tag, a, ⟨_, rfl⟩, rfl, l, b, ⟨hl, rfl⟩, n, c, ⟨hn, rfl⟩, ys,
      ⟨rfl, fits, rfl⟩, rfl, rfl⟩
    exact ⟨⟨hl, hn, fits⟩, by simp [F, UIntSize.bytes]⟩
  · rintro ⟨⟨hl, hn, fits⟩, rfl⟩
    exact ⟨marker, _, ⟨by unfold Fits; decide, rfl⟩, rfl, label, _, ⟨hl, rfl⟩,
      xs.length, _, ⟨hn, rfl⟩, xs, ⟨rfl, fits, (List.append_nil _).symm⟩, rfl, rfl⟩

end Cylor.Wire
