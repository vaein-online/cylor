/-
History revision 2, the signer's side of an accepted history. A history
statement is a bottom entry into XMSS whose context names one application,
index and preceding commitment. The publication policy compares all such
statements with one list of committed claims. Nothing here assumes that
XMSS or the hash is secure, or that a committed claim has a signature.
-/
import Cylor.Publisher
import Cylor.Unforgeable

namespace Cylor.History

/-! Lengths and injectivity of the signed context. -/

private theorem fields_length_le {xs : List Bytes} {x : Bytes} (mem : x ∈ xs) :
    x.length ≤ (fields xs).length := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    simp only [fields, List.length_append, B, be_length]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have := ih later
      omega

/-- A frame that fits has fields that fit. -/
theorem F_fits {label : Bytes} {xs : List Bytes} (fits : Fits (F label xs)) :
    ∀ x ∈ xs, Fits x := by
  intro x mem
  have le := fields_length_le mem
  unfold Fits at *
  simp only [F, List.length_append] at fits
  omega

theorem context_length (D : Domain) (k k' : Nat) {c c' : Bytes} (same : c.length = c'.length) :
    (context D k c).length = (context D k' c').length := by
  simp [context, F, fields, B, be_length, same]

/-- **Scope of one signed statement.** A revision 2 context names exactly
one application, logical index and preceding commitment. -/
theorem context_inj {D D' : Domain} {k k' : Nat} {c c' : Bytes}
    (hk : k < 256 ^ 48) (hk' : k' < 256 ^ 48)
    (fits : Fits (context D k c)) (fits' : Fits (context D' k' c'))
    (h : context D k c = context D' k' c') : D.app = D'.app ∧ k = k' ∧ c = c' := by
  have label : Fits messageLabel := by unfold Fits; decide
  have eq := (F_inj label label (by simp) (by simp) (F_fits fits) (F_fits fits') h).2
  simp only [List.cons.injEq, and_true] at eq
  exact ⟨eq.1, be_inj 48 _ _ hk hk' eq.2.1, eq.2.2⟩

/-- **Revision.** The label is read first, so no input framed under another
label, including `history-message-v1`, is a revision 2 context. -/
theorem context_label {D : Domain} {k : Nat} {c label : Bytes} {xs : List Bytes}
    (hl : Fits label) (count : xs.length < 256 ^ 4) (hx : ∀ x ∈ xs, Fits x)
    (fits : Fits (context D k c)) (h : F label xs = context D k c) :
    label = messageLabel ∧ xs = [D.app, be 48 k, c] :=
  F_inj hl (by unfold Fits; decide) count (by simp) hx (F_fits fits) h

/-! Runs over a concatenation. -/

theorem run_append (D : Domain) (k : Nat) (c : Bytes) (xs ys : List Claim) :
    run D k c (xs ++ ys) = run D (k + xs.length) (run D k c xs) ys := by
  induction xs generalizing k c with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append]
    simp only [run, List.length_cons]
    rw [ih, show k + 1 + xs.length = k + (xs.length + 1) by omega]

theorem fitsRun_append (D : Domain) (k : Nat) (c : Bytes) (xs ys : List Claim) :
    fitsRun D k c (xs ++ ys) ↔
      fitsRun D k c xs ∧ fitsRun D (k + xs.length) (run D k c xs) ys := by
  induction xs generalizing k c with
  | nil => simp [fitsRun, run]
  | cons a xs ih =>
    rw [List.cons_append]
    simp only [fitsRun, run, List.length_cons]
    rw [ih, show k + 1 + xs.length = k + (xs.length + 1) by omega, and_assoc]

theorem frames_append (D : Domain) (k : Nat) (c : Bytes) (xs ys : List Claim) :
    frames D k c (xs ++ ys) =
      frames D k c xs ++ frames D (k + xs.length) (run D k c xs) ys := by
  induction xs generalizing k c with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append]
    simp only [frames, run, List.length_cons]
    rw [ih, show k + 1 + xs.length = k + (xs.length + 1) by omega, List.cons_append]

theorem fitsRun_take {D : Domain} {k : Nat} {c : Bytes} {xs : List Claim}
    (h : fitsRun D k c xs) (n : Nat) : fitsRun D k c (xs.take n) := by
  rw [← List.take_append_drop n xs] at h
  exact ((fitsRun_append ..).mp h).1

theorem frames_take {D : Domain} {k : Nat} {c : Bytes} {xs : List Claim} {n : Nat} {l : Bytes}
    (mem : l ∈ frames D k c (xs.take n)) : l ∈ frames D k c xs := by
  rw [← List.take_append_drop n xs, frames_append]
  exact List.mem_append_left _ mem

/-- The claims from position `start` up to `stop` are hashed by the run
of the whole list, starting from the commitment of the first `start`. -/
theorem slice {D : Domain} {c : Bytes} {xs : List Claim} {start stop : Nat}
    (le : start ≤ stop) (within : stop ≤ xs.length) :
    let mid := (xs.take stop).drop start
    mid.length = stop - start ∧
    run D 0 c (xs.take stop) = run D start (run D 0 c (xs.take start)) mid ∧
    (fitsRun D 0 c xs → fitsRun D start (run D 0 c (xs.take start)) mid) ∧
    ∀ l ∈ frames D start (run D 0 c (xs.take start)) mid, l ∈ frames D 0 c xs := by
  have size : (xs.take start).length = start := by
    rw [List.length_take]
    omega
  have split : xs.take stop = xs.take start ++ (xs.take stop).drop start := by
    have := (List.take_append_drop start (xs.take stop)).symm
    rwa [List.take_take, Nat.min_eq_left le] at this
  refine ⟨by simp [List.length_take]; omega, ?_, ?_, ?_⟩
  · conv => lhs; rw [split, run_append, size, Nat.zero_add]
  · intro fits
    have part := fitsRun_take fits stop
    rw [split, fitsRun_append, size, Nat.zero_add] at part
    exact part.2
  · intro l mem
    apply frames_take (n := stop)
    rw [split, frames_append, size, Nat.zero_add]
    exact List.mem_append_right _ mem

/-! The publication policy. -/

/-- The signer entered XMSS at address `a`, a slot path followed by a
position, on exactly this context and message. Delivery, publication and
the returned bytes play no part. -/
def Entered (H : Honest) (a : List Nat) (x M : Bytes) : Prop :=
  ∃ P i r, a = P ++ [i] ∧ Fits r ∧ Fits x ∧ Fits M ∧
    H.signed P i = some (msgInput H.R P i r x M)

/-- **Publication policy** for one application, measured against the
claims the signer has committed. Every history statement that entered
XMSS names an index up to the next free one and the commitment of exactly
the claims below it. It demands no signature for any claim. -/
def OnChain (H : Honest) (D : Domain) (ledger : List Claim) : Prop :=
  ∀ a k c M, Entered H a (context D k c) M → k < 256 ^ 48 →
    k ≤ ledger.length ∧ c = run D 0 (Publisher.genesis D) (ledger.take k)

/-- A statement that entered XMSS off the ledger's chain: its index lies
past the next free one, or its commitment is not the ledger's. -/
def Violation (H : Honest) (D : Domain) (ledger : List Claim) : Prop :=
  ∃ a k c M, Entered H a (context D k c) M ∧ k < 256 ^ 48 ∧
    ¬ (k ≤ ledger.length ∧ c = run D 0 (Publisher.genesis D) (ledger.take k))

theorem policy_or_violation (H : Honest) (D : Domain) (ledger : List Claim) :
    OnChain H D ledger ∨ Violation H D ledger := by
  by_cases bad : Violation H D ledger
  · exact .inr bad
  · refine .inl fun a k c M entered bound => Classical.byContradiction fun off => ?_
    exact bad ⟨a, k, c, M, entered, bound, off⟩

/-- A signer with a single entry: the statement at index 1 over one claim. -/
private def lone (D : Domain) (x : Claim) (M : Bytes) (fits : Fits M)
    (framed : Fits (context D 1 (run D 0 (Publisher.genesis D) [x]))) : Honest where
  R := []
  desc := fun _ => []
  signed := fun P i =>
    if P = [] ∧ i = 0 then
      some (msgInput [] [] 0 [] (context D 1 (run D 0 (Publisher.genesis D) [x])) M)
    else none
  desc_fits := by
    intro _
    show ([] : Bytes).length < 256 ^ 8
    decide
  discipline := by
    intro P i m h
    dsimp only at h
    split at h
    · rename_i at_root
      obtain ⟨rfl, rfl⟩ := at_root
      cases h
      exact ⟨by decide, .inr ⟨[], _, M, by unfold Fits; decide, framed, fits, rfl⟩⟩
    · cases h

/-- **A committed claim needs no signature.** For any domain and any first
claim, some signer keeps the publication policy for the ledger holding
that claim and enters XMSS for index 1 over it, yet never enters XMSS for
index 0. So the policy together with a later signed statement gives no
entry into XMSS for an earlier index. -/
theorem unsigned_claim (D : Domain) (x : Claim) (M : Bytes) (fits : Fits M)
    (framed : Fits (context D 1 (run D 0 (Publisher.genesis D) [x]))) :
    ∃ H : Honest, OnChain H D [x] ∧
      Entered H [0] (context D 1 (run D 0 (Publisher.genesis D) [x])) M ∧
      ∀ a c doc, ¬ Entered H a (context D 0 c) doc := by
  have only : ∀ {a k c doc}, Entered (lone D x M fits framed) a (context D k c) doc →
      k < 256 ^ 48 → 1 = k ∧ run D 0 (Publisher.genesis D) [x] = c := by
    rintro a k c doc ⟨P, i, r, _, hr, hx, hM, signed⟩ bound
    change (if P = [] ∧ i = 0 then some _ else none) = some _ at signed
    split at signed
    · rename_i at_root
      obtain ⟨rfl, rfl⟩ := at_root
      have eq := Option.some.inj signed
      have ctx := (msgInput_inj (by unfold Fits; decide) framed fits hr hx hM eq).2.1
      exact (context_inj (by decide) bound framed hx ctx).2
    · cases signed
  refine ⟨lone D x M fits framed, ?_, ?_, ?_⟩
  · intro a k c doc entered bound
    obtain ⟨rfl, rfl⟩ := only entered bound
    exact ⟨Nat.le_refl _, rfl⟩
  · exact ⟨[], 0, [], rfl, by unfold Fits; decide, framed, fits, rfl⟩
  · intro a c doc entered
    exact absurd (only entered (by decide)).1 (by decide)

/-! What the ledger's own claims record. -/

/-- **Every committed claim entered XMSS.** Each claim of the ledger names
the address and the document digest of an entry into XMSS, made under the
context of its index and the commitment of the claims below it. Every
digit of the address fits U32, so the claim's address bytes name this one
address (`pathEnc_inj`). The publication policy does not give this
(`unsigned_claim`). It says nothing about the bytes the entry returned. -/
def LedgerEntered (H : Honest) (D : Domain) (ledger : List Claim) : Prop :=
  ∀ k x, ledger[k]? = some x → ∃ a M, (∀ i ∈ a, i < 256 ^ 4) ∧
    x = ⟨pathEnc a, Publisher.digest D k (run D 0 (Publisher.genesis D) (ledger.take k)) M⟩ ∧
    Entered H a (context D k (run D 0 (Publisher.genesis D) (ledger.take k))) M

/-- **Another entry for one index.** The signer entered XMSS for index
`k` at an address other than `a`, under the same context, and the
ledger's claim at `k` records that other entry. Together with an entry at
`a` this is two entries of the log for one index. A signing call whose
result was never committed, followed by a new call for the same index,
leaves exactly this. It says nothing about any signature bytes. -/
def Resigned (H : Honest) (D : Domain) (ledger : List Claim) (a : List Nat) (k : Nat)
    (c : Bytes) : Prop :=
  ∃ b M, b ≠ a ∧ (∀ i ∈ b, i < 256 ^ 4) ∧ Entered H b (context D k c) M ∧
    ledger[k]? = some ⟨pathEnc b, Publisher.digest D k c M⟩

/-- For an address whose digits fit U32, the other entry has other
address bytes. So the committed claim is not a claim at `a`. -/
theorem Resigned.other {H : Honest} {D : Domain} {ledger : List Claim} {a : List Nat} {k : Nat}
    {c : Bytes} (h : Resigned H D ledger a k c) (digits : ∀ i ∈ a, i < 256 ^ 4) (M : Bytes) :
    ledger[k]? ≠ some ⟨pathEnc a, Publisher.digest D k c M⟩ := by
  obtain ⟨b, N, ne, bound, _, at_k⟩ := h
  intro same
  rw [at_k] at same
  have address : pathEnc b = pathEnc a := congrArg Claim.address (Option.some.inj same)
  exact ne (pathEnc_inj b a bound digits address)

/-- Where the statement signed at address `a` stands against the ledger's
claim at its own index. Nothing is committed at that index yet. Or the
committed claim is this statement's claim. Or the ledger records another
entry for the same index. -/
def Placed (H : Honest) (D : Domain) (ledger : List Claim) (a : List Nat) (k : Nat)
    (c M : Bytes) : Prop :=
  k = ledger.length ∨ ledger[k]? = some ⟨pathEnc a, Publisher.digest D k c M⟩ ∨
    Resigned H D ledger a k c

/-- One position of the log holds one statement. -/
theorem Entered.same {H : Honest} {a : List Nat} {x y M N : Bytes}
    (first : Entered H a x M) (second : Entered H a y N) : x = y ∧ M = N := by
  obtain ⟨P, i, r, rfl, hr, hx, hM, signed⟩ := first
  obtain ⟨Q, j, s, eq, hs, hy, hN, other⟩ := second
  obtain ⟨rfl, tail⟩ := List.append_inj' eq rfl
  obtain rfl : i = j := by simpa using tail
  rw [signed] at other
  exact (msgInput_inj hr hx hM hs hy hN (Option.some.inj other)).2

/-- **A signed statement against the ledger's claim at its own index.**
Assume the publication policy and a signer that enters XMSS for every
committed claim. Then a history statement that entered XMSS names the
next free index, or its claim is the committed claim, or the ledger
records another entry for the same index. The proof compares entries of
the signer's log. It uses no property of the hash. -/
theorem Entered.placed {H : Honest} {D : Domain} {ledger : List Claim} {a : List Nat} {k : Nat}
    {c M : Bytes} (entered : Entered H a (context D k c) M) (policy : OnChain H D ledger)
    (entries : LedgerEntered H D ledger) (bound : k < 256 ^ 48) :
    Placed H D ledger a k c M := by
  obtain ⟨le, rfl⟩ := policy a k c M entered bound
  by_cases last : k = ledger.length
  · exact .inl last
  right
  have lt : k < ledger.length := by omega
  obtain ⟨b, N, digits, eq, other⟩ := entries k ledger[k] (List.getElem?_eq_getElem lt)
  by_cases one : b = a
  · subst b
    obtain ⟨_, rfl⟩ := entered.same other
    exact .inl (by rw [List.getElem?_eq_getElem lt, eq])
  · exact .inr ⟨b, N, one, digits, other, by rw [List.getElem?_eq_getElem lt, eq]⟩

/-- A signer with two statements for index 0: one at position 0, never
committed, and one at position 1. -/
private def twice (D : Domain) (M N : Bytes) (fM : Fits M) (fN : Fits N)
    (framed : Fits (context D 0 (Publisher.genesis D))) : Honest where
  R := []
  desc := fun _ => []
  signed := fun P i =>
    if P = [] ∧ i = 0 then some (msgInput [] [] 0 [] (context D 0 (Publisher.genesis D)) M)
    else if P = [] ∧ i = 1 then
      some (msgInput [] [] 1 [] (context D 0 (Publisher.genesis D)) N)
    else none
  desc_fits := by
    intro _
    show ([] : Bytes).length < 256 ^ 8
    decide
  discipline := by
    intro P i m h
    dsimp only at h
    split at h
    · rename_i at_zero
      obtain ⟨rfl, rfl⟩ := at_zero
      cases h
      exact ⟨by decide, .inr ⟨[], _, M, by unfold Fits; decide, framed, fM, rfl⟩⟩
    · split at h
      · rename_i at_one
        obtain ⟨rfl, rfl⟩ := at_one
        cases h
        exact ⟨by decide, .inr ⟨[], _, N, by unfold Fits; decide, framed, fN, rfl⟩⟩
      · cases h

/-- **A verified record need not be the committed one.** For any domain
and two documents, equal or not, some signer keeps the publication policy
and enters XMSS for every committed claim, and its log still holds a
statement for index 0 whose claim is not the claim committed at index 0.
So these two properties compare no record with the ledger at its own
index beyond `Entered.placed`. -/
theorem lost_statement (D : Domain) (M N : Bytes) (fM : Fits M) (fN : Fits N)
    (framed : Fits (context D 0 (Publisher.genesis D))) :
    ∃ H : Honest, ∃ ledger : List Claim,
      OnChain H D ledger ∧ LedgerEntered H D ledger ∧ ledger.length = 1 ∧
      Entered H [0] (context D 0 (Publisher.genesis D)) M ∧
      ledger[0]? ≠ some ⟨pathEnc [0], Publisher.digest D 0 (Publisher.genesis D) M⟩ := by
  have empty : Fits ([] : Bytes) := by unfold Fits; decide
  have only : ∀ {a k c doc}, Entered (twice D M N fM fN framed) a (context D k c) doc →
      k < 256 ^ 48 → 0 = k ∧ Publisher.genesis D = c := by
    rintro a k c doc ⟨P, i, r, _, hr, hx, hM, signed⟩ bound
    change (if P = [] ∧ i = 0 then some _ else if P = [] ∧ i = 1 then some _ else none) =
      some _ at signed
    split at signed
    · rename_i at_zero
      obtain ⟨rfl, rfl⟩ := at_zero
      have ctx := (msgInput_inj empty framed fM hr hx hM (Option.some.inj signed)).2.1
      exact (context_inj (by decide) bound framed hx ctx).2
    · split at signed
      · rename_i at_one
        obtain ⟨rfl, rfl⟩ := at_one
        have ctx := (msgInput_inj empty framed fN hr hx hM (Option.some.inj signed)).2.1
        exact (context_inj (by decide) bound framed hx ctx).2
      · cases signed
  refine ⟨twice D M N fM fN framed,
    [⟨pathEnc [1], Publisher.digest D 0 (Publisher.genesis D) N⟩], ?_, ?_, rfl, ?_, ?_⟩
  · intro a k c doc entered bound
    obtain ⟨rfl, rfl⟩ := only entered bound
    exact ⟨Nat.zero_le _, rfl⟩
  · intro k x at_k
    cases k with
    | zero =>
      obtain rfl : _ = x := Option.some.inj at_k
      exact ⟨[1], N, by simp, rfl, [], 1, [], rfl, empty, framed, fN, rfl⟩
    | succ k => simp at at_k
  · exact ⟨[], 0, [], rfl, empty, framed, fM, rfl⟩
  · intro same
    have address : pathEnc [1] = pathEnc [0] := congrArg Claim.address (Option.some.inj same)
    exact absurd address (by decide)

/-- An opening from a start on the ledger's chain to a signed statement
equals the ledger over that interval, or two evaluated step frames collide. -/
theorem anchored {H : Honest} {D : Domain} {ledger : List Claim}
    (policy : OnChain H D ledger)
    (ledgerFits : fitsRun D 0 (Publisher.genesis D) ledger)
    {start : Nat} {origin : Bytes} {mid : List Claim} {a : List Nat} {k : Nat} {c M : Bytes}
    (anchor : origin = run D 0 (Publisher.genesis D) (ledger.take start))
    (fits : fitsRun D start origin mid) (count : start + mid.length = k)
    (opened : run D start origin mid = c)
    (entered : Entered H a (context D k c) M) (bound : k < 256 ^ 48) :
    k ≤ ledger.length ∧
    (mid = (ledger.take k).drop start ∨
      ∃ l ∈ frames D start origin mid,
        ∃ r ∈ frames D 0 (Publisher.genesis D) ledger, Collision D l r) := by
  obtain ⟨inside, signed⟩ := policy a k c M entered bound
  obtain ⟨size, same, theirs, evaluated⟩ :=
    slice (D := D) (c := Publisher.genesis D) (show start ≤ k by omega) inside
  rw [← anchor] at same theirs evaluated
  refine ⟨inside, ?_⟩
  rcases history_binding D start origin origin mid _ (by omega) fits (theirs ledgerFits)
      (opened.trans (signed.trans same)) with ⟨_, equal⟩ | ⟨l, mine, r, other, hit⟩
  · exact .inl equal
  · exact .inr ⟨l, mine, r, evaluated r other, hit⟩

end Cylor.History
