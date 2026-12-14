/-
The profile is trusted configuration. All dimensions and sizes are
computed as Nat, including the exclusive upper bound on a U384 index.
-/
import Cylor.Frame
import Cylor.Derivation
import Cylor.Packing

namespace Cylor.Wire

structure Profile where
  high : Fin 16
  low : Fin 16
  deriving DecidableEq, Repr

namespace Profile

def depth (p : Profile) := p.high.val + 1
def width (p : Profile) := Cylor.width p.low.val
def capacity (p : Profile) := p.width ^ p.depth

def ofByte (b : Byte) : Profile :=
  ⟨⟨b.val / 16, by omega⟩, ⟨b.val % 16, by omega⟩⟩

def toByte (p : Profile) : Byte :=
  ⟨16 * p.high.val + p.low.val, by omega⟩

theorem decode_byte (p : Profile) : ofByte p.toByte = p := by
  cases p
  simp only [ofByte, toByte, Profile.mk.injEq, Fin.ext_iff]
  omega

theorem encode_byte (b : Byte) : (ofByte b).toByte = b :=
  Fin.ext (Nat.div_add_mod b.val 16)

def decode : Bytes → Option Profile
  | [b] => some (ofByte b)
  | _ => none

theorem decode_iff {p input} : decode input = some p ↔ input = [p.toByte] := by
  cases input with
  | nil => simp [decode]
  | cons b tail =>
    cases tail with
    | nil =>
      simp only [decode, Option.some.injEq, List.cons.injEq, and_true]
      exact ⟨fun h => h ▸ (encode_byte b).symm, fun h => h ▸ decode_byte p⟩
    | cons => simp [decode]

/-- Construct from requested dimensions only after checking the exact
power of two. Neither nibble may wrap. -/
def ofDimensions (d b : Nat) : Option Profile :=
  let k := b.log2 - 9
  if h : 1 ≤ d ∧ d ≤ 16 ∧ k < 16 ∧ b = Cylor.width k then
    some ⟨⟨d-1, by omega⟩, ⟨k, h.2.2.1⟩⟩
  else none

theorem dimensions_iff {d b p} :
    ofDimensions d b = some p ↔ d = p.depth ∧ b = p.width := by
  constructor
  · unfold ofDimensions
    dsimp only
    split
    · rintro h
      cases h
      simp only [depth, width]
      omega
    · simp
  · rintro ⟨rfl, rfl⟩
    simp [ofDimensions, depth, width, Cylor.width, Nat.log2_two_pow, p.low.isLt,
      Nat.succ_le_of_lt p.high.isLt]
    refine ⟨?_, ?_⟩
    · simp [Nat.add_sub_cancel_left, p.low.isLt, Nat.succ_le_of_lt p.high.isLt]
    · cases p; simp [Fin.ext_iff, Nat.add_sub_cancel_left]

theorem width_le (p : Profile) : p.width ≤ 256 ^ 4 :=
  (packing_ok p.low.val p.low.isLt).2.2.1

theorem capacity_bound (p : Profile) :
    0 < p.capacity ∧ p.capacity ≤ 256 ^ 48 := by
  have w : p.width ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  have d : p.depth ≤ 16 := p.high.isLt
  exact ⟨Nat.pow_pos (Nat.pow_pos (by decide)), Nat.le_trans (Nat.pow_le_pow_left w _)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) d) (by decide))⟩

/-- Byte lengths derived from the same functions as the packing proof. -/
structure Sizes where
  publicKey : Nat
  signature : Nat
  descriptor : Nat
  xmss : Nat
  address : Nat
  package : Nat
  skip : Nat
  deriving DecidableEq, Repr

def sizes (p : Profile) : Sizes :=
  let sig := sigLen p.depth p.width
  let pathBytes := 4 * p.depth
  { publicKey := pkLen p.width
    signature := sig
    descriptor := descLen (keys p.width)
    xmss := xmssSigLen (height p.width)
    address := pathBytes
    package := 48 + 64 + sig
    skip := pathBytes + 64 }

/-- Compare a bridge's actual length by quotient and remainder before
attempting to consume an untrusted count of entries. -/
def bridgeFits (p : Profile) (count available : Nat) : Bool :=
  available / p.sizes.skip == count && available % p.sizes.skip == 0

theorem bridge_iff {p : Profile} {count available} :
    p.bridgeFits count available ↔ available = count * p.sizes.skip := by
  have pos : p.sizes.skip > 0 := by simp [sizes]
  simp only [bridgeFits, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨rfl, remainder⟩
    have eq := Nat.div_add_mod available p.sizes.skip
    rw [remainder, Nat.add_zero, Nat.mul_comm] at eq
    exact eq.symm
  · rintro rfl
    simp [Nat.mul_div_cancel _ pos]

def readDigit (p : Profile) (input : Bytes) : Option (Nat × Bytes) := do
  let (i, rest) ← readUInt .u32 input
  if i < p.width then some (i, rest) else none

theorem digit_iff {p : Profile} {input i rest} :
    p.readDigit input = some (i, rest) ↔ i < p.width ∧ input = be 4 i ++ rest := by
  simp only [readDigit, Option.bind_eq_bind, Option.bind_eq_some, Prod.exists,
    readUInt_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨_, eq⟩, lt, rfl, rfl⟩
    exact ⟨lt, eq⟩
  · rintro ⟨lt, eq⟩
    exact ⟨i, rest, ⟨Nat.lt_of_lt_of_le lt p.width_le, eq⟩, lt, rfl, rfl⟩

/-- Supply the expected number of digits from the trusted slot level.
Use zero for the root and p.depth for a complete address. -/
def encodePath (p : Profile) (n : Nat) (xs : List Nat) : Option Bytes :=
  if n ≤ p.depth ∧ xs.length = n ∧ (∀ i ∈ xs, i < p.width) then some (pathEnc xs) else none

def readPath (p : Profile) (n : Nat) (input : Bytes) : Option (List Nat × Bytes) :=
  if n ≤ p.depth then readMany p.readDigit n input else none

theorem readPath_iff {p : Profile} {n input xs rest} :
    p.readPath n input = some (xs, rest) ↔
      n ≤ p.depth ∧ xs.length = n ∧ (∀ i ∈ xs, i < p.width) ∧ input = pathEnc xs ++ rest := by
  rw [readPath, Option.ite_none_right_eq_some]
  exact and_congr_right fun _ =>
    many_iff (put := be 4) digit_iff rfl (fun _ _ => rfl)

theorem path_iff {p : Profile} {n xs input} :
    finish (p.readPath n) input = some xs ↔ p.encodePath n xs = some input := by
  rw [finish_iff, readPath_iff]
  simp [encodePath, Option.ite_none_right_eq_some, and_assoc, eq_comm]

/-- This bound applies when constructing an index for publication.
A reader can still parse any U384 to diagnose an impossible signed claim. -/
def encodeIndex (p : Profile) (k : Nat) : Option Bytes :=
  if k < p.capacity then encodeUInt .u384 k else none

theorem index_iff {p : Profile} {k input} :
    p.encodeIndex k = some input ↔ k < p.capacity ∧ input = be 48 k := by
  rw [encodeIndex, Option.ite_none_right_eq_some]
  apply and_congr_right
  intro h
  have fit : k < 256 ^ UIntSize.u384.bytes := Nat.lt_of_lt_of_le h p.capacity_bound.2
  rw [encodeUInt, if_pos fit, Option.some.injEq]
  exact eq_comm

end Profile

end Cylor.Wire
