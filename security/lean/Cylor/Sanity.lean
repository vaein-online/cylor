/-
Checks on the model itself. ProofAudit checks the compiled declarations separately.
-/
import Cylor.Strong
import Cylor.Derivation
import Cylor.Packing
namespace Cylor

/-- A toy instance: slots of 4 positions, 2 leaves per key, and an "XMSS" whose signature
is the signed input itself. It is insecure on purpose: it only exercises the verifier. -/
def toy : Scheme where
  XPk := Nat
  XSig := Bytes
  b := 4
  s := 2
  xverify := fun _ _ msg σ => σ == msg
  keyOf := fun _ t => some t
  chainOk := fun _ _ _ _ => true

/-- Root signs child slot `(3)`; that slot signs the message at position 1. Accepted. -/
example :
    let R : Bytes := [1]; let D0 : Bytes := [2]; let D1 : Bytes := [3]
    let ctx : Bytes := [4]; let M : Bytes := [5, 6]
    verifyFrom toy R D0 []
      [{ i := 3, r := [7], dchild := D1, sig := childInput R [] 3 [7] D1 }]
      { i := 1, r := [8], sig := msgInput R [3] 1 [8] ctx M } ctx M = true := by decide

/-- The same signature with another message is rejected. -/
example :
    let R : Bytes := [1]; let D0 : Bytes := [2]; let D1 : Bytes := [3]
    let ctx : Bytes := [4]; let M : Bytes := [5, 6]
    verifyFrom toy R D0 []
      [{ i := 3, r := [7], dchild := D1, sig := childInput R [] 3 [7] D1 }]
      { i := 1, r := [8], sig := msgInput R [3] 1 [8] ctx M } ctx [5, 7] = false := by decide

/-- A position outside the slot is rejected. -/
example :
    let R : Bytes := [1]; let D0 : Bytes := [2]
    verifyFrom toy R D0 [] [] { i := 4, r := [8], sig := msgInput R [] 4 [8] [4] [5] }
      [4] [5] = false := by decide

/-- The signer behind the first example: one child certificate and one message. The
signer's rules (`Honest`) can be met by a signer that actually signs. -/
def toySigner : Honest where
  R := [1]
  desc := fun P => if P = [3] then [3] else [2]
  signed := fun P i =>
    if P = [] ∧ i = 3 then some (childInput [1] [] 3 [7] [3])
    else if P = [3] ∧ i = 1 then some (msgInput [1] [3] 1 [8] [4] [5, 6])
    else none
  desc_fits := by intro P; unfold Fits; dsimp only; split <;> decide
  discipline := by
    intro P i m h
    dsimp only at h ⊢
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨by decide, Or.inl ⟨[7], by unfold Fits; decide, ?_⟩⟩
      simpa using h.symm
    · split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        refine ⟨by decide, Or.inr ⟨[8], [4], [5, 6], by unfold Fits; decide,
          by unfold Fits; decide, by unfold Fits; decide, ?_⟩⟩
        simpa using h.symm
      · simp at h

/-- For that signer the verified address `(3, 1)` is where the message was signed. -/
example : Issued toySigner [3] 1 [4] [5, 6] := ⟨[8], rfl⟩

end Cylor
