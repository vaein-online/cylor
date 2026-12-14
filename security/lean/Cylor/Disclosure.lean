/- Cylor v3 §§4–5. Count links from the tail when disclosing, and from
the supplied disclosure when verifying. Neither walk needs a cache. -/
import Cylor.Seeds

namespace Cylor.Disclosure

variable {α : Type} {m : Type → Type} [Monad m]

/-- Apply the same link at every step. Keep only the current value. -/
@[specialize] def forward (link : α → m α) : Nat → α → m α
  | 0, x => pure x
  | n + 1, x => do forward link n (← link x)

/-- z[0], starting at z[b]. -/
def endpoint (link : α → m α) (b : Nat) (last : α) : m α :=
  forward link b last

/-- z[i+1], including z[b] itself for the final position. -/
def disclose (link : α → m α) {b : Nat} (i : Fin b) (last : α) : m α :=
  forward link (b - (i.val + 1)) last

section Deterministic

variable (link : α → Id α) {b : Nat} (last : α)

theorem forward_add (a n : Nat) :
    forward link n (forward link a last) = forward link (a + n) last := by
  induction a generalizing last with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (link last)

theorem reaches_endpoint (i : Fin b) :
    forward link (i.val + 1) (disclose link i last) = endpoint link b last := by
  rw [disclose, forward_add, Nat.sub_add_cancel i.isLt]
  rfl

/-- One tail and one link throughout. No assumption about how the
intervening positions were used, or about injectivity of the link. -/
theorem gap {i j : Fin b} (lt : i < j) :
    forward link (j.val - i.val) (disclose link j last) = disclose link i last := by
  rw [disclose, forward_add, disclose, show b - (j.val + 1) + (j.val - i.val) =
    b - (i.val + 1) by omega]

end Deterministic

/-- The walk under two related links. -/
theorem forward_related {n : Type → Type} [Monad n] (R : Crypto.Related m n) {link : α → m α}
    {link' : α → n α} (same : ∀ x, R.rel (link x) (link' x)) :
    ∀ (count : Nat) (x : α), R.rel (forward link count x) (forward link' count x)
  | 0, x => R.pure x
  | count + 1, x => R.bind (same x) fun y => forward_related R same count y

end Cylor.Disclosure

namespace Cylor.Crypto.V3

open Wire Disclosure

variable {p : Profile} {m : Type → Type} [Monad m]

/-- The pure provider hashes exactly the §4 frame with ASCII label "link". -/
theorem link_eq (sha512 sha3 : Bytes → Signing.Fixed 64) (N : Digest64)
    (slot : Slot p) (x : Digest64) :
    ofArray (link (ofPure sha512 sha3) N slot x).val =
      (sha3 (F [108, 105, 110, 107]
        [be 4 3 ++ [p.toByte], ofArray N.val, pathEnc slot.val, ofArray x.val])).val := by
  simp only [link, ofPure, cfg, array_roundtrip]
  rfl

section Run

variable (hashes : Hashes m) (N : Digest64) (slot : Slot p)

def endpoint (prk : Digest64) : m Digest64 := do
  Disclosure.endpoint (link hashes N slot) p.width (← tail hashes prk slot)

def disclosure (prk : Digest64) (i : Fin p.width) : m Digest64 := do
  disclose (link hashes N slot) i (← tail hashes prk slot)

/-- §5 step 4. The caller has already checked the position and the XMSS
signature. A provider failure propagates separately from a false verdict. -/
def verifyDisclosure (expected : Digest64) (i : Fin p.width) (r : Digest64) : m Bool := do
  let x ← forward (link hashes N slot) (i.val + 1) r
  return decide (x.val.data = expected.val.data)

end Run

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k) (N : Digest64) (slot : Slot p)
include same

theorem endpoint_related (prk : Digest64) :
    R.rel (endpoint h N slot prk) (endpoint k N slot prk) :=
  R.bind (tail_related R same prk slot) fun _ => forward_related R (fun _ => same.sha3_512 _) _ _

theorem disclosure_related (prk : Digest64) (i : Fin p.width) :
    R.rel (disclosure h N slot prk i) (disclosure k N slot prk i) :=
  R.bind (tail_related R same prk slot) fun _ => forward_related R (fun _ => same.sha3_512 _) _ _

/-- The disclosure check under two related providers. -/
theorem verifyDisclosure_related (expected : Digest64) (i : Fin p.width) (r : Digest64) :
    R.rel (verifyDisclosure h N slot expected i r) (verifyDisclosure k N slot expected i r) :=
  R.bind (forward_related R (fun _ => same.sha3_512 _) _ _) fun _ => R.pure _

end Related

variable (hashes : Hashes Id) (N : Digest64) (slot : Slot p) (prk : Digest64)

theorem verifyDisclosure_iff (expected : Digest64) (i : Fin p.width) (r : Digest64) :
    verifyDisclosure hashes N slot expected i r = true ↔
      forward (link hashes N slot) (i.val + 1) r = expected := by
  let x : Digest64 := forward (link hashes N slot) (i.val + 1) r
  change decide (x.val.data = expected.val.data) = true ↔ x = expected
  rw [decide_eq_true_eq, Subtype.ext_iff]
  exact ⟨fun h => congrArg ByteArray.mk h, fun h => congrArg ByteArray.data h⟩

theorem disclosure_endpoint (i : Fin p.width) :
    forward (link hashes N slot) (i.val + 1) (disclosure hashes N slot prk i) =
      endpoint hashes N slot prk :=
  reaches_endpoint (link hashes N slot) (tail hashes prk slot) i

theorem verify_disclosure (i : Fin p.width) :
    verifyDisclosure hashes N slot (endpoint hashes N slot prk) i
      (disclosure hashes N slot prk i) = true :=
  (verifyDisclosure_iff ..).mpr (disclosure_endpoint hashes N slot prk i)

theorem disclosure_gap {i j : Fin p.width} (lt : i < j) :
    forward (link hashes N slot) (j.val - i.val) (disclosure hashes N slot prk j) =
      disclosure hashes N slot prk i :=
  gap (link hashes N slot) (tail hashes prk slot) lt

end Cylor.Crypto.V3
