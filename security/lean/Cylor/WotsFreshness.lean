/-
The WOTS+ checksum forces at least one chain to start earlier in a
reconstruction for a different digest. This is a property of the actual
131 digits, independent of any model of the hash.
-/
import Cylor.Wots

namespace Cylor.Crypto.Wots

private theorem checksum_order (xs ys : List Digit) (len : xs.length = ys.length)
    (le : ∀ i (h : i < xs.length), xs[i].val ≤ ys[i].val) :
    checksum ys ≤ checksum xs ∧ (checksum xs ≤ checksum ys → xs = ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have first : x.val ≤ y.val := le 0 (by simp)
      have tail := ih ys len fun i h => le (i+1) (by simpa)
      have split (d : Digit) (ds : List Digit) :
          checksum (d :: ds) = 15 - d.val + checksum ds := by simp [checksum]
      rw [split, split]
      refine ⟨by omega, fun h => ?_⟩
      rw [show x = y from Fin.ext (by omega), tail.2 (by omega)]

private theorem at_message (a : Digest64) (i : Nat) (hi : i < 128) :
    ((digits a)[i]'(by omega)).val = ((messageDigits a).toArray.toList[i]'(by simpa)).val := by
  simp (disch := omega) only [digits, Vector.getElem_push_lt, Array.getElem_toList,
    Vector.getElem_toArray]

private theorem digit_eq {xs ys : List Digit} (same : xs = ys) {i : Nat}
    {a : i < xs.length} {b : i < ys.length} : (xs[i]'a).val = (ys[i]'b).val := by
  cases same
  rfl

/-- Even when every message digit has increased or stayed put, the
three checksum digits prevent all the chains moving forward together. -/
theorem earlier_digit {candidate signed : Digest64} (different : candidate ≠ signed) :
    ∃ j : Index, (digits candidate)[j.val].val < (digits signed)[j.val].val := by
  apply Classical.byContradiction
  intro none
  have le (j : Nat) (hj : j < 131) :
      ((digits signed)[j]'hj).val ≤ ((digits candidate)[j]'hj).val :=
    Nat.le_of_not_gt fun h => none ⟨⟨j, hj⟩, h⟩
  have order := checksum_order (messageDigits signed).toArray.toList
    (messageDigits candidate).toArray.toList (by simp) fun i h => by
      have bound : i < 128 := by simpa using h
      rw [← at_message signed i bound, ← at_message candidate i bound]
      exact le i (by omega)
  have same := order.2 (by
    rw [← checksum_exact, ← checksum_exact]
    have a := le 128 (by decide)
    have b := le 129 (by decide)
    have c := le 130 (by decide)
    omega)
  have eq (i : Nat) (hi : i < 128) :
      ((digits candidate)[i]'(by omega)).val = ((digits signed)[i]'(by omega)).val := by
    exact (at_message candidate i hi).trans
      ((digit_eq same.symm).trans (at_message signed i hi).symm)
  apply different
  apply Subtype.ext
  apply congrArg ByteArray.mk
  apply Array.ext _ _ (candidate.property.trans signed.property.symm)
  intro i hi _
  let k : Fin 64 := ⟨i, Nat.lt_of_lt_of_eq hi candidate.property⟩
  apply UInt8.toNat_inj.mp
  exact (digest_byte candidate k).symm.trans (by
    rw [eq _ (by omega), eq _ (by omega)]
    exact digest_byte signed k)

/-- At a leaf with no signature, even the public endpoints alone
leave some chain position strictly earlier than 15 to be supplied. -/
theorem before_endpoint (candidate : Digest64) :
    ∃ j : Index, (digits candidate)[j.val].val < 15 := by
  apply Classical.byContradiction
  intro none
  have full (i : Nat) (hi : i < 131) : ((digits candidate)[i]'hi).val = 15 := by
    have bound : 15 ≤ ((digits candidate)[i]'hi).val := Nat.le_of_not_gt (fun h => none ⟨⟨i, hi⟩, h⟩)
    omega
  have bound := checksum_bound (messageDigits candidate).toArray.toList
  rw [Array.length_toList, Vector.size_toArray, ← checksum_exact] at bound
  simp only [full] at bound
  omega

/-- Distinct leaf, chain, step or selector fields yield distinct
addresses, including those used for the prefix-4 starts. -/
theorem address_inj {q q' : Leaf} {j j' : Index} {k k' : Fin 15} {s s' : Fin 2}
    (eq : address q j k s = address q' j' k' s') :
    q = q' ∧ j = j' ∧ k = k' ∧ s = s' := by
  have h := congrArg Wire.ofArray eq
  simp only [address, Wire.array_roundtrip, List.append_assoc] at h
  obtain ⟨leaf, rest⟩ := List.append_inj (List.append_cancel_left h) (by simp [be_length])
  obtain ⟨chain, rest⟩ := List.append_inj rest (by simp [be_length])
  obtain ⟨step, selector⟩ := List.append_inj rest (by simp [be_length])
  exact ⟨Fin.ext (be_inj 4 _ _ (by omega) (by omega) leaf),
    Fin.ext (be_inj 4 _ _ (by omega) (by omega) chain),
    Fin.ext (be_inj 4 _ _ (by omega) (by omega) step),
    Fin.ext (be_inj 4 _ _ (by omega) (by omega) selector)⟩

/-- Two suffixes starting at the same digit with the same endpoint
either started alike or actually merged at one step in those suffixes. -/
theorem chain_match (hashes : Hashes Id) (pub : Digest64) (q : Leaf) (j : Index)
    (x y : Digest64) (start n : Nat) (room : start + n ≤ 15)
    (agree : chain hashes pub q j x start n room = chain hashes pub q j y start n room) :
    x = y ∨ ∃ i : Nat, ∃ hi : i < n,
      chain hashes pub q j x start i (by omega) ≠ chain hashes pub q j y start i (by omega) ∧
      chain hashes pub q j x start (i+1) (by omega) =
        chain hashes pub q j y start (i+1) (by omega) := by
  induction n with
  | zero => exact .inl agree
  | succ n ih =>
    by_cases prev : chain hashes pub q j x start n (by omega) =
                    chain hashes pub q j y start n (by omega)
    · rcases ih (by omega) prev with same | ⟨i, hi, diff, merged⟩
      · exact .inl same
      · exact .inr ⟨i, by omega, diff, merged⟩
    · exact .inr ⟨n, by omega, prev, agree⟩

end Cylor.Crypto.Wots
