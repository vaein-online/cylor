/-
History revision 2. A reader has fixed R and app. A claim is the encoded
address and document digest. Both full records and skip entries yield claims.
The theorem exhibits two different hash inputs from the actual computations
when two different histories end at the same commitment.
-/
import Cylor.Encoding
namespace Cylor.History

/-- Share the exact frame constructors between total hashes and
fallible providers. All binding statements use the total instance. -/
structure DomainM (m : Type → Type) where
  root : Bytes
  app : Bytes
  hash : Bytes → m Bytes

abbrev Domain := DomainM Id

structure Claim where
  address : Bytes
  digest : Bytes

-- ASCII history-message-v2, history-document-v2 and history-step-v2.
def messageLabel : Bytes := [104, 105, 115, 116, 111, 114, 121, 45, 109, 101, 115, 115, 97, 103, 101, 45, 118, 50]
def documentLabel : Bytes := [104, 105, 115, 116, 111, 114, 121, 45, 100, 111, 99, 117, 109, 101, 110, 116, 45, 118, 50]
def stepLabel : Bytes := [104, 105, 115, 116, 111, 114, 121, 45, 115, 116, 101, 112, 45, 118, 50]

def context (D : DomainM m) (k : Nat) (c : Bytes) : Bytes :=
  F messageLabel [D.app, be 48 k, c]

def documentInput (D : DomainM μ) (x m : Bytes) : Bytes :=
  F documentLabel [D.root, x, m]

def stepInput (D : DomainM m) (k : Nat) (c : Bytes) (a : Claim) : Bytes :=
  F stepLabel [D.root, a.address, context D k c, a.digest]

def Collision (D : Domain) (l r : Bytes) : Prop :=
  l ≠ r ∧ D.hash l = D.hash r

def FitFields (xs : List Bytes) : Prop := ∀ x ∈ xs, Fits x

/-- A change of document under a fixed signed context that preserves its
digest gives the two distinct framed inputs to a collision. -/
theorem document_binding (D : Domain) (x m m' : Bytes)
    (hl : FitFields [D.root, x, m]) (hr : FitFields [D.root, x, m'])
    (h : D.hash (documentInput D x m) = D.hash (documentInput D x m')) :
    m = m' ∨ Collision D (documentInput D x m) (documentInput D x m') := by
  by_cases eq : documentInput D x m = documentInput D x m'
  · left
    have fits : Fits documentLabel := by unfold Fits; decide
    have same := (F_inj fits fits (by simp) (by simp) hl hr eq).2
    simpa using same
  · exact .inr ⟨eq, h⟩

def FitsStep (D : Domain) (k : Nat) (c : Bytes) (a : Claim) : Prop :=
  FitFields [D.app, be 48 k, c] ∧
  FitFields [D.root, a.address, context D k c, a.digest]

theorem step_input_inj {D : Domain} {k : Nat} {c c' : Bytes} {a b : Claim}
    (hl : FitsStep D k c a) (hr : FitsStep D k c' b)
    (h : stepInput D k c a = stepInput D k c' b) :
    c = c' ∧ a = b := by
  have fs : Fits stepLabel := by unfold Fits; decide
  have fm : Fits messageLabel := by unfold Fits; decide
  have eq := (F_inj fs fs (by simp) (by simp) hl.2 hr.2 h).2
  simp at eq
  have ctx := (F_inj fm fm (by simp) (by simp) hl.1 hr.1 eq.2.1).2
  cases a
  cases b
  simp_all

def run (D : Domain) (k : Nat) (c : Bytes) : List Claim → Bytes
  | [] => c
  | a :: tail => run D (k+1) (D.hash (stepInput D k c a)) tail

def frames (D : Domain) (k : Nat) (c : Bytes) : List Claim → List Bytes
  | [] => []
  | a :: tail =>
    stepInput D k c a :: frames D (k+1) (D.hash (stepInput D k c a)) tail

def fitsRun (D : Domain) (k : Nat) (c : Bytes) : List Claim → Prop
  | [] => True
  | a :: tail =>
    FitsStep D k c a ∧ fitsRun D (k+1) (D.hash (stepInput D k c a)) tail

/-- At the same starting index and ending height, equal heads imply equal
starting commitments and claims, or a collision between actual step frames.
A run may start at a checkpoint. No unseen signature is assumed to exist. -/
theorem history_binding (D : Domain) (k : Nat) (c c' : Bytes) (xs ys : List Claim)
    (len : xs.length = ys.length) (hl : fitsRun D k c xs) (hr : fitsRun D k c' ys)
    (h : run D k c xs = run D k c' ys) :
    (c = c' ∧ xs = ys) ∨
    ∃ l ∈ frames D k c xs, ∃ r ∈ frames D k c' ys, Collision D l r := by
  induction xs generalizing k c c' ys with
  | nil =>
    cases ys with
    | nil => exact .inl ⟨h, rfl⟩
    | cons => simp at len
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [fitsRun] at hl hr
      simp only [run] at h
      simp only [frames]
      rcases ih _ _ _ ys (by simpa using len) hl.2 hr.2 h with ⟨same, tail⟩ | diff
      · by_cases eq : stepInput D k c a = stepInput D k c' b
        · obtain ⟨hc, ha⟩ := step_input_inj hl.1 hr.1 eq
          exact .inl ⟨hc, by rw [ha, tail]⟩
        · exact .inr ⟨_, List.mem_cons_self .., _, List.mem_cons_self .., eq, same⟩
      · obtain ⟨l, inL, r, inR, coll⟩ := diff
        exact .inr ⟨l, List.mem_cons_of_mem _ inL, r, List.mem_cons_of_mem _ inR, coll⟩

end Cylor.History
