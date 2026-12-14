/-
Spec §3, "Packing positions into standard XMSS keys", and the size formulas of §7.
Result: one position, one leaf. Two positions of a slot never share a leaf of the same key.
-/
namespace Cylor

/-- Position `i` uses key `i / s` and leaf `i % s`. Same key and same leaf means same
position. -/
theorem leaf_inj {s i j : Nat} (h1 : i / s = j / s) (h2 : i % s = j % s) : i = j := by
  calc i = s * (i / s) + i % s := (Nat.div_add_mod i s).symm
    _ = s * (j / s) + j % s := by rw [h1, h2]
    _ = j := Nat.div_add_mod j s

/-- Width code (low nibble of the profile byte) to positions per slot. -/
def width (c : Nat) : Nat := 2 ^ (9 + c)

/-- XMSS tree height for a slot of `b` positions: the largest of 10, 16, 20 with `2^h ≤ b`,
and 10 below 1,024. -/
def height (b : Nat) : Nat := if 2 ^ 20 ≤ b then 20 else if 2 ^ 16 ≤ b then 16 else 10

/-- XMSS keys per slot, `g = ceil(b / s)`. -/
def keys (b : Nat) : Nat := (b + 2 ^ height b - 1) / 2 ^ height b

/-- For all 16 widths: the keys cover every position, the last key is needed, the digit
fits a `U32`, and a slot has at most 32 keys. -/
theorem packing_ok : ∀ c, c < 16 →
    width c ≤ keys (width c) * 2 ^ height (width c) ∧
    (keys (width c) - 1) * 2 ^ height (width c) < width c ∧
    width c ≤ 256 ^ 4 ∧ 1 ≤ keys (width c) ∧ keys (width c) ≤ 32 := by decide

/-- Every position of a slot lands on a key that the descriptor holds. -/
theorem key_in_range {c i : Nat} (hc : c < 16) (hi : i < width c) :
    i / 2 ^ height (width c) < keys (width c) := by
  have h := (packing_ok c hc).1
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)

/-- §7 sizes: XMSS signature, descriptor, public key, detached signature. -/
def xmssSigLen (h : Nat) : Nat := 4 + 64 + 131 * 64 + 64 * h
def descLen (g : Nat) : Nat := 64 + 132 * g
def pkLen (b : Nat) : Nat := 5 + 64 + descLen (keys b)
def sigLen (d b : Nat) : Nat := 1 + d * (68 + xmssSigLen (height b)) + (d - 1) * descLen (keys b)

/-- Profile `0x22`, three layers of 2,048: 397-byte key, 28,137-byte signature. -/
example : pkLen 2048 = 397 ∧ sigLen 3 2048 = 28137 := by decide

/-- WOTS+ with 64-byte digests and base 16: 128 digest digits, 3 checksum digits (the
largest checksum, 128 × 15 = 1,920, fits in 3 base-16 digits and not in 2). -/
example : 64 * 8 / 4 = 128 ∧ 128 * 15 < 16 ^ 3 ∧ 16 ^ 2 ≤ 128 * 15 ∧ 128 + 3 = 131 := by decide

end Cylor
