/-
The composition theorem: an accepted signature on a message the signer never signed
contains a forgery against one of the signer's XMSS keys.
-/
import Cylor.Scheme
namespace Cylor

theorem lblChild_fits : Fits lblChild := by unfold Fits; decide
theorem lblMessage_fits : Fits lblMessage := by unfold Fits; decide
theorem be4_fits (i : Nat) : Fits (be 4 i) := by unfold Fits; rw [be_length]; decide

/-- Record types cannot be confused: the label is read first. -/
theorem label_ne {xs ys : List Bytes} : F lblChild xs ≠ F lblMessage ys := by
  intro h
  simp only [F] at h
  have h1 := (B_append_inj lblChild_fits lblMessage_fits (List.append_cancel_left h)).1
  exact absurd h1 (by decide)

/-- Same label, same number of fields, same first two fields: the third fields agree and so
does what follows. -/
theorem F_third {l a c x y : Bytes} {xs ys : List Bytes} (hlen : xs.length = ys.length)
    (hx : Fits x) (hy : Fits y)
    (h : F l (a :: c :: x :: xs) = F l (a :: c :: y :: ys)) : x = y ∧ fields xs = fields ys := by
  simp only [F, fields, List.length_cons, hlen] at h
  have h := List.append_cancel_left h
  have h := List.append_cancel_left h
  have h := List.append_cancel_left h
  have h := List.append_cancel_left h
  have h := List.append_cancel_left h
  exact B_append_inj hx hy h

/-- One signed message input stands for one context and one message. -/
theorem msgInput_inj {R : Bytes} {P : List Nat} {i : Nat} {r r' ctx ctx' M M' : Bytes}
    (hr : Fits r) (hc : Fits ctx) (hM : Fits M) (hr' : Fits r') (hc' : Fits ctx')
    (hM' : Fits M') (h : msgInput R P i r ctx M = msgInput R P i r' ctx' M') :
    r = r' ∧ ctx = ctx' ∧ M = M' := by
  simp only [msgInput] at h
  have h2 := (F_third (xs := [r, ctx, M]) (ys := [r', ctx', M']) rfl
    (be4_fits i) (be4_fits i) h).2
  have h3 := fields_inj [r, ctx, M] [r', ctx', M'] rfl
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption) h2
  simpa using h3

/-- An input the signer signed at position `j` names position `j`. -/
theorem signed_index (H : Honest) {P : List Nat} {j i : Nat} {r : Bytes} {rest : List Bytes}
    {l : Bytes} (hi : i < 256 ^ 4)
    (hform : (l = lblChild ∧ rest.length = 1) ∨ (l = lblMessage ∧ rest.length = 2))
    (h : H.signed P j = some (F l (H.R :: pathEnc P :: be 4 i :: r :: rest))) : j = i := by
  obtain ⟨hj, hd⟩ := H.discipline P j _ h
  rcases hd with ⟨r', _, e⟩ | ⟨r', ctx', M', _, _, _, e⟩
  · rcases hform with ⟨rfl, hl⟩ | ⟨rfl, _⟩
    · simp only [childInput] at e
      have := (F_third (by simpa using hl) (be4_fits i) (be4_fits j) e).1
      exact (be_inj 4 _ _ hi hj this).symm
    · exact absurd e.symm label_ne
  · rcases hform with ⟨rfl, _⟩ | ⟨rfl, hl⟩
    · exact absurd e label_ne
    · simp only [msgInput] at e
      have := (F_third (by simpa using hl) (be4_fits i) (be4_fits j) e).1
      exact (be_inj 4 _ _ hi hj this).symm

/-- A child certificate the signer signed carries the signer's own descriptor for that
child. -/
theorem signed_child_desc (H : Honest) {P : List Nat} {i : Nat} {r D : Bytes}
    (hr : Fits r) (hD : Fits D)
    (h : H.signed P i = some (childInput H.R P i r D)) : D = H.desc (P ++ [i]) := by
  obtain ⟨_, hd⟩ := H.discipline P i _ h
  rcases hd with ⟨r', hr', e⟩ | ⟨_, _, _, _, _, _, e⟩
  · simp only [childInput] at e
    have h2 := (F_third (xs := [r, D]) (ys := [r', H.desc (P ++ [i])]) rfl
      (be4_fits i) (be4_fits i) e).2
    have h3 := fields_inj [r, D] [r', H.desc (P ++ [i])] rfl
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact hr'
          · exact H.desc_fits _) h2
    simpa using (List.cons.inj (List.cons.inj h3).2).1
  · exact absurd e label_ne

/-- One XMSS check the verifier makes while reading a signature from slot `P`: the slot,
position, input bytes and XMSS signature of one of the signature's own records. -/
inductive Level (S : Scheme) (R : Bytes) (m : MsgRec S) (ctx M : Bytes) :
    List Nat → List (ChildRec S) → List Nat → Nat → Bytes → S.XSig → Prop
  | message {P : List Nat} :
      Level S R m ctx M P [] P m.i (msgInput R P m.i m.r ctx M) m.sig
  | child {P : List Nat} {c : ChildRec S} {cs : List (ChildRec S)} :
      Level S R m ctx M P (c :: cs) P c.i (childInput R P c.i c.r c.dchild) c.sig
  | deeper {P : List Nat} {c : ChildRec S} {cs : List (ChildRec S)} {Q : List Nat} {i : Nat}
      {input : Bytes} {σ : S.XSig} :
      Level S R m ctx M (P ++ [c.i]) cs Q i input σ → Level S R m ctx M P (c :: cs) Q i input σ

/-- **A forgery inside this signature.** One of its own records carries an XMSS signature
that verifies under a key of a slot the signer opened, on the input the verifier computed
for that record, and that slot never signed this input at any position.

`XmssForgery` only says that such a signature exists somewhere. For a working signature
scheme that is no event: the key owner could always compute one. This predicate names the
record. It is false whenever every record of the signature carries an input the signer
logged in that slot (`ForgedIn.absent`).

The key is the signer's own key for that slot. The predicate does not record which
descriptor the verifier held when it reached the record. `extract_located` finds the
first record where the verifier's path leaves the signer's log. -/
def ForgedIn (S : Scheme) (H : Honest) (P : List Nat) (cs : List (ChildRec S)) (m : MsgRec S)
    (ctx M : Bytes) : Prop :=
  ∃ (Q : List Nat) (i : Nat) (pk : S.XPk) (input : Bytes) (σ : S.XSig),
    Level S H.R m ctx M P cs Q i input σ ∧
    Opened H Q ∧ i < S.b ∧ S.keyOf (H.desc Q) (i / S.s) = some pk ∧
    S.xverify pk (i % S.s) input σ = true ∧ ∀ j, H.signed Q j ≠ some input

theorem ForgedIn.forgery {S : Scheme} {H : Honest} {P : List Nat} {cs : List (ChildRec S)}
    {m : MsgRec S} {ctx M : Bytes} : ForgedIn S H P cs m ctx M → XmssForgery S H
  | ⟨Q, i, pk, input, σ, _, rest⟩ => ⟨Q, i, pk, input, σ, rest⟩

/-- A signature whose every record carries an input the signer signed in that slot holds
no forgery. So `ForgedIn` is false for whatever the signer itself produced. -/
theorem ForgedIn.absent {S : Scheme} {H : Honest} {P : List Nat} {cs : List (ChildRec S)}
    {m : MsgRec S} {ctx M : Bytes}
    (signed : ∀ Q i input σ, Level S H.R m ctx M P cs Q i input σ → ∃ j, H.signed Q j = some input) :
    ¬ ForgedIn S H P cs m ctx M := by
  rintro ⟨Q, i, _, input, σ, level, _, _, _, _, fresh⟩
  obtain ⟨j, found⟩ := signed Q i input σ level
  exact fresh j found

/-- **Located extraction.** If the verifier accepts from an opened slot, the signer signed
this context and message at exactly the address the verifier returns, with the disclosure
and field bounds it checked, or one of this signature's own records is a forgery. -/
theorem extract_located (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4) :
    ∀ (cs : List (ChildRec S)) (P : List Nat) (m : MsgRec S) (ctx M : Bytes),
      Opened H P →
      verifyFrom S H.R (H.desc P) P cs m ctx M = true →
      (Fits m.r ∧ Fits ctx ∧ Fits M ∧
        H.signed (P ++ cs.map (·.i)) m.i =
          some (msgInput H.R (P ++ cs.map (·.i)) m.i m.r ctx M)) ∨
      ForgedIn S H P cs m ctx M := by
  intro cs
  induction cs with
  | nil =>
    intro P m ctx M hop hv
    simp only [verifyFrom, levelOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hr, hc⟩, hM⟩, ⟨hi, hk⟩, _⟩ := hv
    cases hkey : S.keyOf (H.desc P) (m.i / S.s) with
    | none => simp [hkey] at hk
    | some pk =>
      simp only [hkey] at hk
      by_cases hs : H.signed P m.i = some (msgInput H.R P m.i m.r ctx M)
      · exact .inl ⟨hr, hc, hM, by simpa using hs⟩
      · right
        refine ⟨P, m.i, pk, _, m.sig, .message, hop, hi, hkey, hk, ?_⟩
        intro j hj
        have : j = m.i := signed_index H (by omega) (Or.inr ⟨rfl, rfl⟩) hj
        subst this; exact hs hj
  | cons c cs ih =>
    intro P m ctx M hop hv
    simp only [verifyFrom, levelOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hr, hD⟩, ⟨hi, hk⟩, _⟩, hrest⟩ := hv
    cases hkey : S.keyOf (H.desc P) (c.i / S.s) with
    | none => simp [hkey] at hk
    | some pk =>
      simp only [hkey] at hk
      by_cases hs : H.signed P c.i = some (childInput H.R P c.i c.r c.dchild)
      · have hdesc := signed_child_desc H hr hD hs
        rw [hdesc] at hs hrest
        rcases ih (P ++ [c.i]) m ctx M (Opened.child hop hs) hrest with
          ok | ⟨Q, i, pk', input, σ, level, rest⟩
        · exact .inl (by simpa using ok)
        · exact .inr ⟨Q, i, pk', input, σ, .deeper level, rest⟩
      · right
        refine ⟨P, c.i, pk, _, c.sig, .child, hop, hi, hkey, hk, ?_⟩
        intro j hj
        have : j = c.i := signed_index H (by omega) (Or.inl ⟨rfl, rfl⟩) hj
        subst this; exact hs hj

/-- **Every certificate carries an input the signer signed.** If the verifier accepts from
an opened slot, each child record carries the child input the signer signed at the slot
and position where the verifier read it, or one of this signature's own records is a
forgery. `before` are the records above `c`: their positions lead from `P` to the slot
of `c`.

This is about the signed input: the position, the disclosure and the child descriptor.
It does not say that the record's XMSS signature is the one the signer released. -/
theorem certified_located (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4) :
    ∀ (cs : List (ChildRec S)) (P : List Nat) (m : MsgRec S) (ctx M : Bytes),
      Opened H P →
      verifyFrom S H.R (H.desc P) P cs m ctx M = true →
      (∀ (before : List (ChildRec S)) (c : ChildRec S) (after : List (ChildRec S)),
        cs = before ++ c :: after →
        Fits c.r ∧ Fits c.dchild ∧
          H.signed (P ++ before.map (·.i)) c.i =
            some (childInput H.R (P ++ before.map (·.i)) c.i c.r c.dchild)) ∨
      ForgedIn S H P cs m ctx M := by
  intro cs
  induction cs with
  | nil =>
    intro P m ctx M _ _
    left
    intro before c after h
    simp at h
  | cons c cs ih =>
    intro P m ctx M hop hv
    simp only [verifyFrom, levelOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hr, hD⟩, ⟨hi, hk⟩, _⟩, hrest⟩ := hv
    cases hkey : S.keyOf (H.desc P) (c.i / S.s) with
    | none => simp [hkey] at hk
    | some pk =>
      simp only [hkey] at hk
      by_cases hs : H.signed P c.i = some (childInput H.R P c.i c.r c.dchild)
      · have hdesc := signed_child_desc H hr hD hs
        have own := hs
        rw [hdesc] at own hrest
        rcases ih (P ++ [c.i]) m ctx M (Opened.child hop own) hrest with
          below | ⟨Q, i, pk', input, σ, level, rest⟩
        · left
          intro before c' after h
          cases before with
          | nil =>
            obtain ⟨rfl, _⟩ := List.cons.inj h
            exact ⟨hr, hD, by simpa using hs⟩
          | cons b before =>
            obtain ⟨rfl, rest⟩ := List.cons.inj h
            simpa [List.append_assoc] using below before c' after rest
        · exact .inr ⟨Q, i, pk', input, σ, .deeper level, rest⟩
      · right
        refine ⟨P, c.i, pk, _, c.sig, .child, hop, hi, hkey, hk, ?_⟩
        intro j hj
        have : j = c.i := signed_index H (by omega) (Or.inl ⟨rfl, rfl⟩) hj
        subst this; exact hs hj

/-- Retain the actual disclosure and field bounds checked by the verifier.
They let a concrete signer invert the frame and recover the request.
The forgery alternative is the weaker existence form of `extract_located`. -/
theorem extract_exact (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (P : List Nat) (m : MsgRec S) (ctx M : Bytes)
    (opened : Opened H P) (accepted : verifyFrom S H.R (H.desc P) P cs m ctx M = true) :
    (Fits m.r ∧ Fits ctx ∧ Fits M ∧
      H.signed (P ++ cs.map (·.i)) m.i =
        some (msgInput H.R (P ++ cs.map (·.i)) m.i m.r ctx M)) ∨ XmssForgery S H :=
  (extract_located S H hb cs P m ctx M opened accepted).imp id ForgedIn.forgery

/-- **Extraction.** Start at any opened slot `P` with the signer's descriptor. If the
verifier accepts, then either the signer signed this context and message at exactly the
address the verifier returns, or the signature contains an XMSS forgery. -/
theorem extract (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4) :
    ∀ (cs : List (ChildRec S)) (P : List Nat) (m : MsgRec S) (ctx M : Bytes),
      Opened H P →
      verifyFrom S H.R (H.desc P) P cs m ctx M = true →
      Issued H (P ++ cs.map (·.i)) m.i ctx M ∨ XmssForgery S H := by
  intro cs P m ctx M opened accepted
  rcases extract_exact S H hb cs P m ctx M opened accepted with ⟨_, _, _, same⟩ | forged
  · exact .inl ⟨m.r, same⟩
  · exact .inr forged

/-- **Unforgeability of the composition.** The verifier starts at the root. If it accepts
`(ctx, M)` and the signer never signed that pair at any address, the signature contains a
forgery against one XMSS key of a slot the signer opened. -/
theorem unforgeable (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (m : MsgRec S) (ctx M : Bytes)
    (accepted : verifyFrom S H.R (H.desc []) [] cs m ctx M = true)
    (fresh : ∀ P i, ¬ Issued H P i ctx M) : XmssForgery S H := by
  rcases extract S H hb cs [] m ctx M Opened.root accepted with h | h
  · exact absurd h (fresh _ _)
  · exact h

/-- **Unforgeability, located.** If the verifier accepts `(ctx, M)` from the root and the
signer never signed that pair at any address, one of this signature's own records is a
forgery against an XMSS key of a slot the signer opened. -/
theorem unforgeable_located (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (m : MsgRec S) (ctx M : Bytes)
    (accepted : verifyFrom S H.R (H.desc []) [] cs m ctx M = true)
    (fresh : ∀ P i, ¬ Issued H P i ctx M) : ForgedIn S H [] cs m ctx M := by
  rcases extract_located S H hb cs [] m ctx M Opened.root accepted with ⟨_, _, _, same⟩ | h
  · exact absurd ⟨m.r, same⟩ (fresh _ _)
  · exact h

/-- **The address is authentic, located.** If no record of this signature is a forgery,
the tuple the verifier returns is the address at which the signer signed this context and
message. The premise concerns this signature only. -/
theorem address_located (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (m : MsgRec S) (ctx M : Bytes)
    (accepted : verifyFrom S H.R (H.desc []) [] cs m ctx M = true)
    (clean : ¬ ForgedIn S H [] cs m ctx M) : Issued H (cs.map (·.i)) m.i ctx M := by
  rcases extract_located S H hb cs [] m ctx M Opened.root accepted with ⟨_, _, _, same⟩ | h
  · exact ⟨m.r, by simpa using same⟩
  · exact absurd h clean

/-- **The address is authentic too.** Without a forgery, the tuple the verifier returns is
the address at which the signer signed this context and message. The premise excludes
every forgery that exists, which is more than a working scheme allows. Prefer
`address_located`. -/
theorem address_authentic (S : Scheme) (H : Honest) (hb : S.b ≤ 256 ^ 4)
    (cs : List (ChildRec S)) (m : MsgRec S) (ctx M : Bytes)
    (accepted : verifyFrom S H.R (H.desc []) [] cs m ctx M = true)
    (noForgery : ¬ XmssForgery S H) : Issued H (cs.map (·.i)) m.i ctx M := by
  rcases extract S H hb cs [] m ctx M Opened.root accepted with h | h
  · simpa using h
  · exact absurd h noForgery

end Cylor
