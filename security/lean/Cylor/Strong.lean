/-
Non-malleability. If XMSS signatures cannot be re-made (strong unforgeability), a Cylor
signature cannot be altered either: an accepted signature is, byte for byte, one the signer
released.
-/
import Cylor.Unforgeable
namespace Cylor

/-- Every record of the signature is a record the signer produced: the signed input and the
XMSS signature released for it. `xsig P i` is the XMSS signature released at position `i`
of slot `P`. -/
def AllIssued (S : Scheme) (H : Honest) (xsig : List Nat → Nat → Option S.XSig) :
    List Nat → List (ChildRec S) → MsgRec S → Bytes → Bytes → Prop
  | P, [], m, ctx, M =>
      Fits m.r ∧ Fits ctx ∧ Fits M ∧
      H.signed P m.i = some (msgInput H.R P m.i m.r ctx M) ∧ xsig P m.i = some m.sig
  | P, c :: cs, m, ctx, M =>
      Fits c.r ∧ Fits c.dchild ∧
      H.signed P c.i = some (childInput H.R P c.i c.r c.dchild) ∧ xsig P c.i = some c.sig ∧
      AllIssued S H xsig (P ++ [c.i]) cs m ctx M

/-- A strong forgery against one XMSS key of the signer: a verifying pair
`(input, signature)` that the slot never released. -/
def StrongXmssForgery (S : Scheme) (H : Honest) (xsig : List Nat → Nat → Option S.XSig) :
    Prop :=
  ∃ (P : List Nat) (i : Nat) (pk : S.XPk) (msg : Bytes) (σ : S.XSig),
    Opened H P ∧ i < S.b ∧ S.keyOf (H.desc P) (i / S.s) = some pk ∧
    S.xverify pk (i % S.s) msg σ = true ∧
    ∀ j, ¬ (H.signed P j = some msg ∧ xsig P j = some σ)

theorem extract_strong (S : Scheme) (H : Honest) (xsig : List Nat → Nat → Option S.XSig)
    (hb : S.b ≤ 256 ^ 4) :
    ∀ (cs : List (ChildRec S)) (P : List Nat) (m : MsgRec S) (ctx M : Bytes),
      Opened H P →
      verifyFrom S H.R (H.desc P) P cs m ctx M = true →
      AllIssued S H xsig P cs m ctx M ∨ StrongXmssForgery S H xsig := by
  intro cs
  induction cs with
  | nil =>
    intro P m ctx M hop hv
    simp only [verifyFrom, levelOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hr, hctx⟩, hM⟩, ⟨hi, hk⟩, _⟩ := hv
    cases hkey : S.keyOf (H.desc P) (m.i / S.s) with
    | none => simp [hkey] at hk
    | some pk =>
      simp only [hkey] at hk
      by_cases hs : H.signed P m.i = some (msgInput H.R P m.i m.r ctx M) ∧
          xsig P m.i = some m.sig
      · left; exact ⟨hr, hctx, hM, hs.1, hs.2⟩
      · right
        refine ⟨P, m.i, pk, _, m.sig, hop, hi, hkey, hk, ?_⟩
        intro j hj
        have : j = m.i := signed_index H (by omega) (Or.inr ⟨rfl, rfl⟩) hj.1
        subst this; exact hs hj
  | cons c cs ih =>
    intro P m ctx M hop hv
    simp only [verifyFrom, levelOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hr, hD⟩, ⟨hi, hk⟩, _⟩, hrest⟩ := hv
    cases hkey : S.keyOf (H.desc P) (c.i / S.s) with
    | none => simp [hkey] at hk
    | some pk =>
      simp only [hkey] at hk
      by_cases hs : H.signed P c.i = some (childInput H.R P c.i c.r c.dchild) ∧
          xsig P c.i = some c.sig
      · have hdesc := signed_child_desc H hr hD hs.1
        have hs1 := hs.1
        rw [hdesc] at hs1 hrest
        rcases ih (P ++ [c.i]) m ctx M (Opened.child hop hs1) hrest with h | h
        · left; exact ⟨hr, hD, hs.1, hs.2, h⟩
        · right; exact h
      · right
        refine ⟨P, c.i, pk, _, c.sig, hop, hi, hkey, hk, ?_⟩
        intro j hj
        have : j = c.i := signed_index H (by omega) (Or.inl ⟨rfl, rfl⟩) hj.1
        subst this; exact hs hj

/-- Two fully issued signatures at the same address are the same signature on the same
context and message. -/
theorem issued_unique (S : Scheme) (H : Honest) (xsig : List Nat → Nat → Option S.XSig) :
    ∀ (cs cs' : List (ChildRec S)) (P : List Nat) (m m' : MsgRec S) (ctx ctx' M M' : Bytes),
      AllIssued S H xsig P cs m ctx M → AllIssued S H xsig P cs' m' ctx' M' →
      cs.map (·.i) = cs'.map (·.i) → m.i = m'.i →
      cs = cs' ∧ m = m' ∧ ctx = ctx' ∧ M = M' := by
  intro cs
  induction cs with
  | nil =>
    intro cs' P m m' ctx ctx' M M' h h' hmap hi
    cases cs' with
    | cons _ _ => simp at hmap
    | nil =>
      obtain ⟨hr, hc, hM, hs, hx⟩ := h
      obtain ⟨hr', hc', hM', hs', hx'⟩ := h'
      rw [← hi] at hs' hx'
      have e := Option.some.inj (hs.symm.trans hs')
      have e2 := (F_third (xs := [m.r, ctx, M]) (ys := [m'.r, ctx', M']) rfl
        (be4_fits _) (be4_fits _) e).2
      have e3 := fields_inj [m.r, ctx, M] [m'.r, ctx', M'] rfl
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) e2
      have e4 := Option.some.inj (hx.symm.trans hx')
      simp at e3
      obtain ⟨er, ec, eM⟩ := e3
      refine ⟨rfl, ?_, ec, eM⟩
      cases m; cases m'; simp_all
  | cons c cs ih =>
    intro cs' P m m' ctx ctx' M M' h h' hmap hi
    cases cs' with
    | nil => simp at hmap
    | cons c' cs' =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      obtain ⟨hci, hmap⟩ := hmap
      obtain ⟨hr, hD, hs, hx, hrest⟩ := h
      obtain ⟨hr', hD', hs', hx', hrest'⟩ := h'
      rw [← hci] at hs' hx' hrest'
      have e := Option.some.inj (hs.symm.trans hs')
      have e2 := (F_third (xs := [c.r, c.dchild]) (ys := [c'.r, c'.dchild]) rfl
        (be4_fits _) (be4_fits _) e).2
      have e3 := fields_inj [c.r, c.dchild] [c'.r, c'.dchild] rfl
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption) e2
      have e4 := Option.some.inj (hx.symm.trans hx')
      simp at e3
      obtain ⟨er, eD⟩ := e3
      have hc : c = c' := by cases c; cases c'; simp_all
      obtain ⟨h1, h2, h3, h4⟩ := ih cs' (P ++ [c.i]) m m' ctx ctx' M M' hrest hrest' hmap hi
      exact ⟨by rw [hc, h1], h2, h3, h4⟩

/-- **Strong unforgeability of the composition.** An accepted signature is made only of
records the signer released, or it contains a strong XMSS forgery. -/
theorem strongly_unforgeable (S : Scheme) (H : Honest)
    (xsig : List Nat → Nat → Option S.XSig) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (m : MsgRec S) (ctx M : Bytes)
    (accepted : verifyFrom S H.R (H.desc []) [] cs m ctx M = true) :
    AllIssued S H xsig [] cs m ctx M ∨ StrongXmssForgery S H xsig :=
  extract_strong S H xsig hb cs [] m ctx M Opened.root accepted

/-- **Non-malleability.** Two accepted signatures with the same address are identical and
sign the same context and message, unless one of them contains a strong XMSS forgery. -/
theorem non_malleable (S : Scheme) (H : Honest)
    (xsig : List Nat → Nat → Option S.XSig) (hb : S.b ≤ 256 ^ 4)
    (cs cs' : List (ChildRec S)) (m m' : MsgRec S) (ctx ctx' M M' : Bytes)
    (acc : verifyFrom S H.R (H.desc []) [] cs m ctx M = true)
    (acc' : verifyFrom S H.R (H.desc []) [] cs' m' ctx' M' = true)
    (sameAddress : cs.map (·.i) = cs'.map (·.i) ∧ m.i = m'.i)
    (noForgery : ¬ StrongXmssForgery S H xsig) :
    cs = cs' ∧ m = m' ∧ ctx = ctx' ∧ M = M' := by
  rcases strongly_unforgeable S H xsig hb cs m ctx M acc with h | h
  · rcases strongly_unforgeable S H xsig hb cs' m' ctx' M' acc' with h' | h'
    · exact issued_unique S H xsig cs cs' [] m m' ctx ctx' M M' h h' sameAddress.1 sameAddress.2
    · exact absurd h' noForgery
  · exact absurd h noForgery

end Cylor
