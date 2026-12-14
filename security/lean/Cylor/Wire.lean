/-
Checked encodings for Cylor §3 and history revision 2. A reader consumes
one value and returns the unused suffix. At an object boundary, finish
requires that the entire input has been consumed.
-/
import Cylor.Scheme

namespace Cylor.Wire

def toArray (xs : Bytes) : ByteArray :=
  ⟨(xs.map fun b => UInt8.mk (.ofFin b)).toArray⟩

/-- Fill the hash provider's buffer without another list of the framed bytes. -/
private def fill (acc : ByteArray) (xs : Bytes) : ByteArray :=
  xs.foldl (fun a b => a.push (UInt8.mk (.ofFin b))) acc

private theorem fill_data (acc : ByteArray) (xs : Bytes) :
    (fill acc xs).data.toList =
      acc.data.toList ++ xs.map (fun b => UInt8.mk (.ofFin b)) := by
  induction xs generalizing acc with
  | nil => simp [fill]
  | cons b xs ih =>
    change (fill (acc.push (UInt8.mk (.ofFin b))) xs).data.toList = _
    rw [ih]
    simp [ByteArray.push]

private def fillArray (xs : Bytes) := fill (ByteArray.mkEmpty xs.length) xs

@[csimp] theorem toArray_eq_fill : toArray = fillArray := by
  funext xs
  have h : (toArray xs).data = (fillArray xs).data := by
    apply Array.ext'
    simp [fillArray, fill_data, toArray, ByteArray.mkEmpty]
  exact congrArg ByteArray.mk h

def ofArray (xs : ByteArray) : Bytes :=
  xs.data.toList.map fun b => b.toBitVec.toFin

theorem array_roundtrip (xs : Bytes) : ofArray (toArray xs) = xs := by
  simp [ofArray, toArray, List.map_map, Function.comp_def]

theorem bytes_roundtrip (xs : ByteArray) : toArray (ofArray xs) = xs := by
  simp [ofArray, toArray, List.map_map, Function.comp_def]

abbrev Reader (α : Type) := Bytes → Option (α × Bytes)

def finish (read : Reader α) (input : Bytes) : Option α := do
  let (value, rest) ← read input
  if rest = [] then some value else none

theorem finish_iff {read : Reader α} {input value} :
    finish read input = some value ↔ read input = some (value, []) := by
  unfold finish
  cases read input with
  | none => simp
  | some pair => cases pair; simp [Option.ite_none_right_eq_some, and_comm]

/-- Split only the requested prefix. Even a forged U64 length cannot
allocate padding or require a traversal past the end of the input. -/
def readBytes (n : Nat) (input : Bytes) : Option (Bytes × Bytes) :=
  let parts := input.splitAt n
  if parts.1.length = n then some parts else none

theorem readBytes_iff {n input x rest} :
    readBytes n input = some (x, rest) ↔ x.length = n ∧ input = x ++ rest := by
  simp only [readBytes, List.splitAt_eq, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨len, rfl, rfl⟩
    exact ⟨len, (List.take_append_drop ..).symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

inductive UIntSize where
  | u8 | u32 | u64 | u384
  deriving Repr, DecidableEq

def UIntSize.bytes : UIntSize → Nat
  | .u8 => 1
  | .u32 => 4
  | .u64 => 8
  | .u384 => 48

def encodeUInt (w : UIntSize) (n : Nat) : Option Bytes :=
  if n < 256 ^ w.bytes then some (be w.bytes n) else none

def value (xs : Bytes) := xs.foldl (fun acc x => 256 * acc + x.val) 0

private theorem value_snoc (xs : Bytes) (x : Byte) :
    value (xs ++ [x]) = 256 * value xs + x.val := by
  simp [value, List.foldl_append]

theorem value_be {k n : Nat} (h : n < 256 ^ k) : value (be k n) = n := by
  induction k generalizing n with
  | zero => simp at h; subst n; rfl
  | succ k ih =>
    rw [Nat.pow_succ'] at h
    rw [be, value_snoc, ih (Nat.div_lt_of_lt_mul h)]
    exact Nat.div_add_mod _ _

private theorem be_reverse (xs : Bytes) :
    value xs.reverse < 256 ^ xs.reverse.length ∧
    be xs.reverse.length (value xs.reverse) = xs.reverse := by
  induction xs with
  | nil => exact ⟨by decide, rfl⟩
  | cons x xs ih =>
    rw [List.reverse_cons, value_snoc, List.length_append, List.length_singleton]
    constructor
    · rw [Nat.pow_succ']
      have := ih.1
      have := x.isLt
      omega
    · rw [be, Nat.mul_add_div (by decide), Nat.div_eq_of_lt x.isLt,
        Nat.add_zero, ih.2]
      congr 2
      exact Fin.ext (by simp [Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt])

theorem be_value (xs : Bytes) :
    value xs < 256 ^ xs.length ∧ be xs.length (value xs) = xs := by
  simpa using be_reverse xs.reverse

def readUInt (w : UIntSize) (input : Bytes) : Option (Nat × Bytes) := do
  let (xs, rest) ← readBytes w.bytes input
  return (value xs, rest)

theorem readUInt_iff {w input n rest} :
    readUInt w input = some (n, rest) ↔
    n < 256 ^ w.bytes ∧ input = be w.bytes n ++ rest := by
  simp only [readUInt, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists, readBytes_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨xs, _, ⟨len, rfl⟩, rfl, rfl⟩
    rw [← len, (be_value xs).2]
    exact ⟨(be_value xs).1, rfl⟩
  · rintro ⟨fit, rfl⟩
    exact ⟨_, _, ⟨be_length .., rfl⟩, value_be fit, rfl⟩

def decodeUInt (w : UIntSize) := finish (readUInt w)

/-- Both directions include the width check, including leading zeroes. -/
theorem uint_iff {w n input} :
    decodeUInt w input = some n ↔ encodeUInt w n = some input := by
  rw [decodeUInt, finish_iff, readUInt_iff]
  simp [encodeUInt, Option.ite_none_right_eq_some, eq_comm]

theorem uint_max (w : UIntSize) :
    decodeUInt w (be w.bytes (256 ^ w.bytes - 1)) = some (256 ^ w.bytes - 1) ∧
    encodeUInt w (256 ^ w.bytes) = none := by
  have pos : 0 < 256 ^ w.bytes := Nat.pow_pos (by decide)
  simp [uint_iff, encodeUInt, Nat.sub_lt pos (by decide : 0 < 1)]

def encodeField (x : Bytes) : Option Bytes := if Fits x then some (B x) else none

def readField (input : Bytes) : Option (Bytes × Bytes) := do
  let (n, rest) ← readUInt .u64 input
  readBytes n rest

theorem readField_iff {input x rest} :
    readField input = some (x, rest) ↔ Fits x ∧ input = B x ++ rest := by
  simp only [readField, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    readUInt_iff, readBytes_iff]
  constructor
  · rintro ⟨_, _, ⟨fit, rfl⟩, rfl, rfl⟩
    exact ⟨fit, (List.append_assoc ..).symm⟩
  · rintro ⟨fit, rfl⟩
    exact ⟨x.length, x ++ rest, ⟨fit, List.append_assoc ..⟩, rfl, rfl⟩

theorem field_iff {input x} :
    finish readField input = some x ↔ encodeField x = some input := by
  rw [finish_iff, readField_iff]
  simp [encodeField, Option.ite_none_right_eq_some, eq_comm]

end Cylor.Wire
