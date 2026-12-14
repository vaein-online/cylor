/-
Framing for publication, without hashing. The logical index and physical
address are independent inputs. A reader diagnosing an impossible claim
uses the raw U384 and History.context before applying publication bounds.
-/
import Cylor.Profile
import Cylor.History

namespace Cylor.Wire

open History

def publicationContext (p : Profile) (D : Domain) (k : Nat) (before : Bytes) :
    Option Bytes := do
  let i ← p.encodeIndex k
  if before.length = 64 then encodeFrame messageLabel [D.app, i, before] else none

def documentFrame (D : Domain) (x document : Bytes) : Option Bytes :=
  if D.root.length = 64 then encodeFrame documentLabel [D.root, x, document] else none

def stepFrame (p : Profile) (D : Domain) (k : Nat) (before : Bytes)
    (digits : List Nat) (digest : Bytes) : Option Bytes := do
  let a ← p.encodePath p.depth digits
  let x ← publicationContext p D k before
  if D.root.length = 64 ∧ digest.length = 64 then
    encodeFrame stepLabel [D.root, a, x, digest]
  else none

theorem context_eq {p D k before out}
    (h : publicationContext p D k before = some out) :
    k < p.capacity ∧ out = context D k before ∧ FitFields [D.app, be 48 k, before] := by
  simp only [publicationContext, Option.bind_eq_bind, Option.bind_eq_some, Profile.index_iff,
    Option.ite_none_right_eq_some, encodeFrame, Option.some.injEq] at h
  obtain ⟨i, ⟨bound, eq⟩, _, fits, bytes⟩ := h
  subst i
  unfold context
  exact ⟨bound, bytes.symm, fits.2.2⟩

theorem document_eq {D x m out} (h : documentFrame D x m = some out) :
    out = documentInput D x m ∧ FitFields [D.root, x, m] := by
  simp only [documentFrame, Option.ite_none_right_eq_some, encodeFrame,
    Option.some.injEq] at h
  exact ⟨h.2.2.symm, h.2.1.2.2⟩

theorem step_eq {p D k before digits digest out}
    (h : stepFrame p D k before digits digest = some out) :
    let a := Claim.mk (pathEnc digits) digest
    out = stepInput D k before a ∧ FitsStep D k before a := by
  simp only [stepFrame, Option.bind_eq_bind, Option.bind_eq_some, Profile.encodePath,
    Option.ite_none_right_eq_some, Option.some.injEq, encodeFrame] at h
  obtain ⟨_, ⟨_, rfl⟩, x, ctx, _, fits, eq⟩ := h
  obtain ⟨_, same, inner⟩ := context_eq ctx
  subst x
  exact ⟨eq.symm, inner, fits.2.2⟩

end Cylor.Wire
