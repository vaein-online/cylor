import Cylor.Failure

namespace Cylor.Crypto

@[extern "cylor_sha512"]
private opaque sha512Raw (input : @& ByteArray) : IO ByteArray

@[extern "cylor_sha3_512"]
private opaque sha3Raw (input : @& ByteArray) : IO ByteArray

private def checked (raw : IO ByteArray) : IO Digest64 := do
  let some result := digest? (← raw)
    | throw <| IO.userError "expected a 64-byte digest"
  return result

def openSSL : Hashes IO where
  sha512 input := checked (sha512Raw input)
  sha3_512 input := checked (sha3Raw input)

/-- The length check keeps what a foreign call gives: an error, or the
modelled digest. -/
private theorem checked_answers {raw : IO ByteArray} {d : Digest64} (world : IO.RealWorld)
    (h : (∃ e w, raw world = .error e w) ∨ ∃ w, raw world = .ok d.val w) :
    (∃ e w, checked raw world = .error e w) ∨ ∃ w, checked raw world = .ok d w := by
  have ok {α β : Type} {x : IO α} {f : α → IO β} {a : α} {w : IO.RealWorld}
      (at_world : x world = .ok a w) : (x >>= f) world = f a w := by
    show EStateM.bind x f world = _
    unfold EStateM.bind
    simp only [at_world]
  have error {α β : Type} {x : IO α} {f : α → IO β} {e : IO.Error} {w : IO.RealWorld}
      (at_world : x world = .error e w) : (x >>= f) world = .error e w := by
    show EStateM.bind x f world = _
    unfold EStateM.bind
    simp only [at_world]
  unfold checked
  rcases h with ⟨e, w, h⟩ | ⟨w, h⟩
  · exact .inl ⟨e, w, error h⟩
  · refine .inr ⟨w, ?_⟩
    rw [ok h]
    have same : digest? d.val = some d := by simp [digest?, d.property]
    simp only [same]
    rfl

/-- **Only the two foreign calls are assumed.** If each of them ends in an
error or returns the 64 bytes of the modelled digest, `openSSL` is a
provider that throws or answers. `verify_throwing`, `step_throwing` and
`replay_throwing` then speak about the runs of the native drivers. This
package is outside the proof audit. -/
theorem openSSL_answers (hashes : Hashes Id)
    (sha512 : ∀ x world, (∃ e w, sha512Raw x world = .error e w) ∨
      ∃ w, sha512Raw x world = .ok (hashes.sha512 x).val w)
    (sha3 : ∀ x world, (∃ e w, sha3Raw x world = .error e w) ∨
      ∃ w, sha3Raw x world = .ok (hashes.sha3_512 x).val w) :
    ThrowsOrAnswers (ε := IO.Error) (σ := IO.RealWorld) openSSL hashes :=
  ⟨fun x world => checked_answers world (sha512 x world),
    fun x world => checked_answers world (sha3 x world)⟩

end Cylor.Crypto
