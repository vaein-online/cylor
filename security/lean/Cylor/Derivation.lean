/-
Spec §4, key derivation: `K(label, P, extra, n) = HKDF-Expand(prk, F(label, cfg, path(P), extra), n)`.
Result: different (label, slot, block) triples give different HKDF inputs, so a secure PRF
gives them unrelated seeds.
-/
import Cylor.Scheme
namespace Cylor

/-- The `info` string HKDF-Expand receives. -/
def kdfInfo (label cfg : Bytes) (P : List Nat) (extra : Bytes) : Bytes :=
  F label [cfg, pathEnc P, extra]

theorem pathEnc_length : ∀ P : List Nat, (pathEnc P).length = 4 * P.length
  | [] => rfl
  | i :: P => by simp [pathEnc, be_length, pathEnc_length P]; omega

/-- Slot addresses with `U32` digits encode differently. -/
theorem pathEnc_inj : ∀ P Q : List Nat, (∀ i ∈ P, i < 256 ^ 4) → (∀ i ∈ Q, i < 256 ^ 4) →
    pathEnc P = pathEnc Q → P = Q := by
  intro P
  induction P with
  | nil =>
    intro Q _ _ h
    cases Q with
    | nil => rfl
    | cons j Q =>
      have := congrArg List.length h
      simp [pathEnc, be_length] at this
      omega
  | cons i P ih =>
    intro Q hP hQ h
    cases Q with
    | nil =>
      have := congrArg List.length h
      simp [pathEnc, be_length] at this
    | cons j Q =>
      simp only [pathEnc] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp [be_length])
      have hij := be_inj 4 _ _ (hP i (by simp)) (hQ j (by simp)) h1
      have := ih Q (fun a ha => hP a (by simp [ha])) (fun a ha => hQ a (by simp [ha])) h2
      rw [hij, this]

theorem pathEnc_fits {P : List Nat} (h : P.length ≤ 16) : Fits (pathEnc P) := by
  unfold Fits; rw [pathEnc_length]
  have : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  omega

/-- **Derivation inputs are distinct.** Two HKDF `info` strings are equal only for the same
label, the same slot address and the same extra field (the block number). Depth is at most
16 and digits fit a `U32`, as the spec requires. -/
theorem kdfInfo_inj {l l' cfg e e' : Bytes} {P P' : List Nat}
    (hl : Fits l) (hl' : Fits l') (hcfg : Fits cfg) (he : Fits e) (he' : Fits e')
    (hP : P.length ≤ 16) (hP' : P'.length ≤ 16)
    (hd : ∀ i ∈ P, i < 256 ^ 4) (hd' : ∀ i ∈ P', i < 256 ^ 4)
    (h : kdfInfo l cfg P e = kdfInfo l' cfg P' e') : l = l' ∧ P = P' ∧ e = e' := by
  have hfit : ∀ (Q : List Nat) (x : Bytes), Q.length ≤ 16 → Fits x →
      ∀ y ∈ [cfg, pathEnc Q, x], Fits y := by
    intro Q x hQ hx y hy
    simp at hy
    rcases hy with rfl | rfl | rfl
    · exact hcfg
    · exact pathEnc_fits hQ
    · exact hx
  obtain ⟨h1, h2⟩ := F_inj hl hl' (by simp) (by simp) (hfit P e hP he) (hfit P' e' hP' he') h
  have h3 := (List.cons.inj h2).2
  have h4 := (List.cons.inj h3).1
  have h5 := (List.cons.inj (List.cons.inj h3).2).1
  exact ⟨h1, pathEnc_inj _ _ hd hd' h4, h5⟩

end Cylor
