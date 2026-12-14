/- A failed digest call during signing or publication. The results concern
the values returned by the hashing code. Reservation and storage are
separate effects of the host. -/
import Cylor.Failure
import Cylor.SigningKeys
import Cylor.Admission

namespace Cylor.Crypto.V3.Instance

open Wire

variable {p : Profile} {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (inst : Instance p)
include same

/-- A failed link during construction cannot yield a partial slot cache. -/
theorem slotKeys_throwing (slot : Slot p) (s : σ) :
    (∃ e t, inst.slotKeys provider slot s = .error e t) ∨
      ∃ t, inst.slotKeys provider slot s = .ok (inst.slotKeys hashes slot) t :=
  slotKeys_related (throwing ε σ) (throwing_providers same) inst slot s

/-- Given the slot from a successful build, even with a fallible child
lookup, preparation throws or gives the exact original frame. -/
theorem frame_cached_throwing {keys : Slot p → EStateM ε σ (SlotKeys p)}
    (lookup : ∀ slot, (throwing ε σ).rel (keys slot) (inst.slotKeys hashes slot))
    (root : Digest64) (q : Allocator.Call) {slot : Slot p} {i : Fin p.width}
    (located : locate? p q.address = some (slot, i)) (s : σ) :
    let cache := some (inst.slotKeys hashes slot).chain
    (∃ e t, inst.frame provider keys root q cache s = .error e t) ∨
      ∃ t, inst.frame provider keys root q cache s =
        .ok (inst.frame hashes (inst.slotKeys hashes) root q) t := by
  have result := frame_related (throwing ε σ) (throwing_providers same) inst
    (keys' := inst.slotKeys hashes) lookup root q (some (inst.slotKeys hashes slot).chain) s
  rw [inst.frame_cached hashes _ _ _ located] at result
  exact result

end Cylor.Crypto.V3.Instance

namespace Cylor.Crypto.Xmss

open Wire

variable {p : Profile}

/-- The outer `none` is provider failure. The inner `none` is the same
refusal that the deterministic signer returns. -/
theorem signReserved_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (block : Block p) (s : Allocator.State)
    (epoch : Nat) (input : Bytes) :
    signReserved flaky block s epoch input = none ∨
      signReserved flaky block s epoch input = some (signReserved hashes block s epoch input) :=
  signReserved_related failing (failing_providers same) block s epoch input

theorem signReserved_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (block : Block p) (s : Allocator.State)
    (epoch : Nat) (input : Bytes) (state : σ) :
    (∃ e t, signReserved provider block s epoch input state = .error e t) ∨
      ∃ t, signReserved provider block s epoch input state =
        .ok (signReserved hashes block s epoch input) t :=
  signReserved_related (throwing ε σ) (throwing_providers same) block s epoch input state

theorem signReserved_failAt (hashes : Hashes Id) (n : Nat) (block : Block p)
    (s : Allocator.State) (epoch : Nat) (input : Bytes) :
    (signReserved (failAt n hashes) block s epoch input).run 0 =
      if n < calls (signReserved (counted hashes) block s epoch input) then none
      else some (signReserved hashes block s epoch input,
        calls (signReserved (counted hashes) block s epoch input)) :=
  cut_run (signReserved_related (cutAt n) (cutAt_providers n hashes) block s epoch input)
    (signReserved_related counting (counting_providers hashes) block s epoch input)

/-- With a matching reservation, the only successful result is the
canonical signature for the reserved leaf. This includes `IO`. -/
theorem signReserved_shape {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (block : Block p) (s : Allocator.State)
    (epoch : Nat) (input : Bytes) (state : σ) {q} (ok : block.reservedLeaf? s epoch = some q) :
    (∃ e t, signReserved provider block s epoch input state = .error e t) ∨
      ∃ t bytes sig, signReserved provider block s epoch input state = .ok (some bytes) t ∧
        signReserved hashes block s epoch input = some bytes ∧ bytes.length = p.sizes.xmss ∧
        (xmssSignature p).decode bytes = some sig ∧ sig.leaf = q.val := by
  rcases signReserved_throwing same block s epoch input state with failed | ⟨t, returned⟩
  · exact .inl failed
  obtain ⟨bytes, sig, signed, shape⟩ := sign_shape hashes block s epoch input ok
  rw [signed] at returned
  exact .inr ⟨t, bytes, sig, returned, signed, shape⟩

end Cylor.Crypto.Xmss

namespace Cylor.Publisher

open Crypto Wire

/-- A failed admission yields no decision, even on a retry. -/
theorem admitM_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (root app : Bytes) (p : Profile) (view : View)
    (k : Nat) (doc : Bytes) :
    admitM p (domainM flaky root app) view k doc = none ∨
      admitM p (domainM flaky root app) view k doc =
        some (admitM p (domainM hashes root app) view k doc) :=
  admitM_related failing (failing_providers same) root app p view k doc

theorem admitM_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (root app : Bytes) (p : Profile) (view : View)
    (k : Nat) (doc : Bytes) (s : σ) :
    (∃ e t, admitM p (domainM provider root app) view k doc s = .error e t) ∨
      ∃ t, admitM p (domainM provider root app) view k doc s =
        .ok (admitM p (domainM hashes root app) view k doc) t :=
  admitM_related (throwing ε σ) (throwing_providers same) root app p view k doc s

theorem admitM_failAt (hashes : Hashes Id) (n : Nat) (root app : Bytes) (p : Profile)
    (view : View) (k : Nat) (doc : Bytes) :
    (admitM p (domainM (failAt n hashes) root app) view k doc).run 0 =
      if n < calls (admitM p (domainM (counted hashes) root app) view k doc) then none
      else some (admitM p (domainM hashes root app) view k doc,
        calls (admitM p (domainM (counted hashes) root app) view k doc)) :=
  cut_run (admitM_related (cutAt n) (cutAt_providers n hashes) root app p view k doc)
    (admitM_related counting (counting_providers hashes) root app p view k doc)

/-- For the same signature and address, both the document digest and the
new commitment must succeed to return a row. -/
theorem rowM_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (root app : Bytes) (k : Nat) (before doc : Bytes)
    (address : List Nat) (sig : Bytes) :
    rowM (domainM flaky root app) k before doc address sig = none ∨
      rowM (domainM flaky root app) k before doc address sig =
        some (rowM (domainM hashes root app) k before doc address sig) :=
  rowM_related failing (failing_providers same) root app k before doc address sig

theorem rowM_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (root app : Bytes) (k : Nat) (before doc : Bytes)
    (address : List Nat) (sig : Bytes) (s : σ) :
    (∃ e t, rowM (domainM provider root app) k before doc address sig s = .error e t) ∨
      ∃ t, rowM (domainM provider root app) k before doc address sig s =
        .ok (rowM (domainM hashes root app) k before doc address sig) t :=
  rowM_related (throwing ε σ) (throwing_providers same) root app k before doc address sig s

theorem rowM_failAt (hashes : Hashes Id) (n : Nat) (root app : Bytes) (k : Nat)
    (before doc : Bytes) (address : List Nat) (sig : Bytes) :
    (rowM (domainM (failAt n hashes) root app) k before doc address sig).run 0 =
      if n < calls (rowM (domainM (counted hashes) root app) k before doc address sig) then none
      else some (rowM (domainM hashes root app) k before doc address sig,
        calls (rowM (domainM (counted hashes) root app) k before doc address sig)) :=
  cut_run (rowM_related (cutAt n) (cutAt_providers n hashes) root app k before doc address sig)
    (rowM_related counting (counting_providers hashes) root app k before doc address sig)

end Cylor.Publisher
