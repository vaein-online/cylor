/-
History revision 2. Only call link on a local checkpoint and an
independently authenticated later record in the same pinned domain.
-/
import Cylor.History
import Cylor.HistoryRecords
import Cylor.Reader

namespace Cylor.History

open Wire

open Reader (Head Endpoint BridgeCheck)

def ordinal (p : Profile) (digits : List Nat) :=
  digits.foldl (fun n i => n * p.width + i) 0

def claim (x : SkipEntry) : Claim := ⟨pathEnc x.address, x.digest⟩

structure Progress where
  head : Head
  ordered : Bool

def Progress.fits (s : Progress) (last : Nat) : Bool :=
  s.ordered && decide (s.head.nextOrdinal ≤ last)

variable {m : Type → Type} [Monad m]

private def advance (p : Profile) (d : DomainM m) (s : Progress) (x : SkipEntry) :
    m Progress := do
  let pos := ordinal p x.address
  let c ← d.hash (stepInput d s.head.count s.head.commitment (claim x))
  return ⟨⟨s.head.count + 1, c, pos + 1⟩, s.fits pos⟩

def scan (p : Profile) (d : DomainM m) (h : Head) (count : Nat) (input : ByteArray) :=
  foldBridgeM p count input (advance p d) ⟨h, true⟩

inductive Link where
  | linked
  | bridged
  | gap
  | bad_bridge
  | conflict (proof : Option ByteArray)

def classify (e : Endpoint) : Option Progress → BridgeCheck
  | none => .malformed
  | some s =>
    if s.head.commitment ≠ e.before then .mismatch
    else if s.fits e.ordinal then .verified else .unordered

/-- Implementation of Reader.Config.checkBridge for the pure reader.
Its input is already a list, so there is no byte-array conversion. -/
def checkBridge (p : Profile) (d : Domain) (h : Head) (e : Endpoint) (input : Bytes) :
    BridgeCheck :=
  classify e (foldBridge p (e.k - h.count) input (advance p d) ⟨h, true⟩)

theorem checkBridge_eq (p : Profile) (d : Domain) (h : Head) (e : Endpoint) (input : ByteArray) :
    checkBridge p d h e (ofArray input) = classify e (scan p d h (e.k - h.count) input) := by
  rw [checkBridge, scan, foldBridgeM_eq]

private def check (p : Profile) (d : DomainM m) (h : Head) (e : Endpoint)
    (input : ByteArray) : m Link := do
  match classify e (← scan p d h (e.k - h.count) input) with
  | .malformed => return .bad_bridge
  | .mismatch => return .gap
  | .verified => return .bridged
  | .unordered => return .conflict (some input)

/-- The missing records and the arriving record all need positions.
The two authenticated statements alone can also refute a direct link. -/
def Contradiction (h : Head) (e : Endpoint) : Prop :=
  e.ordinal < h.nextOrdinal + (e.k - h.count) ∨
    (e.k = h.count ∧ h.commitment ≠ e.before)

instance (h e) : Decidable (Contradiction h e) := by unfold Contradiction; infer_instance

/-- No bridge is consulted or kept for contradictions visible at the
endpoints. A direct successor permits absent or empty bridge data. -/
def link (p : Profile) (d : DomainM m) (h : Head) (e : Endpoint)
    (_forward : h.count ≤ e.k) (bridge : Option ByteArray) : m Link :=
  if Contradiction h e then pure (.conflict none)
  else if e.k = h.count then
    if (bridge.getD .empty).isEmpty then pure .linked else pure .bad_bridge
  else match bridge with
    | none => pure .gap
    | some input => check p d h e input

section Related

variable {n : Type → Type} [Monad n] (R : Crypto.Related m n)

/-- Only the hash can have effects. Both walks use the same root and
application in every step frame. -/
structure RelatedDomains (d : DomainM m) (d' : DomainM n) : Prop where
  root : d.root = d'.root
  app : d.app = d'.app
  hash : ∀ x, R.rel (d.hash x) (d'.hash x)

variable {d : DomainM m} {d' : DomainM n} (same : RelatedDomains R d d')
include same

theorem scan_related (p : Profile) (h : Head) (count : Nat) (input : ByteArray) :
    R.rel (scan p d h count input) (scan p d' h count input) := by
  refine foldBridgeM_related R p count input (fun s x => ?_) _
  unfold advance stepInput context
  rw [same.root, same.app]
  exact R.bind (same.hash _) fun _ => R.pure _

theorem link_related (p : Profile) (h : Head) (e : Endpoint) (forward : h.count ≤ e.k)
    (bridge : Option ByteArray) :
    R.rel (link p d h e forward bridge) (link p d' h e forward bridge) := by
  unfold link
  split
  · exact R.pure _
  split
  · split <;> exact R.pure _
  split
  · exact R.pure _
  · unfold check
    refine R.bind (scan_related R same _ _ _ _) fun _ => ?_
    split <;> exact R.pure _

end Related

/-- Strict order including the boundary positions, with arbitrary jumps. -/
def Ordered (p : Profile) (first last : Nat) : List SkipEntry → Prop
  | [] => first ≤ last
  | x :: xs => first ≤ ordinal p x.address ∧ Ordered p (ordinal p x.address + 1) last xs

section Deterministic

variable (p : Profile) (d : Domain)

private theorem advance_fold (s : Progress) (xs : List SkipEntry) (last : Nat) :
    let out := xs.foldl (advance p d) s
    out.head.count = s.head.count + xs.length ∧
    out.head.commitment = run d s.head.count s.head.commitment (xs.map claim) ∧
    (out.fits last ↔ s.ordered ∧ Ordered p s.head.nextOrdinal last xs) := by
  induction xs generalizing s with
  | nil => simp [run, Progress.fits, Ordered]
  | cons x xs ih =>
    obtain ⟨count, result, order⟩ := ih (advance p d s x)
    simp only [List.foldl_cons, List.map_cons, run, List.length_cons, Ordered]
    refine ⟨?_, result, order.trans ?_⟩
    · rw [count]
      change s.head.count + 1 + xs.length = _
      omega
    · change (s.fits (ordinal p x.address) ∧ _) ↔ _
      simp [advance, Progress.fits, and_assoc]

/-- Every successful scan has canonical bytes and computes History.run
on those exact claims. The order test includes the arriving ordinal. -/
theorem scan_run (h : Head) (count : Nat) (input : ByteArray) (s : Progress)
    (ok : scan p d h count input = some s) (last : Nat) :
    ∃ xs, ((skipEntry p).many count).encode xs = some (ofArray input) ∧
      s.head.count = h.count + count ∧
      s.head.commitment = run d h.count h.commitment (xs.map claim) ∧
      (s.fits last ↔ Ordered p h.nextOrdinal last xs) := by
  rw [scan, foldBridgeM_eq] at ok
  obtain ⟨xs, enc, rfl⟩ := foldBridge_iff.mp ok
  have len : xs.length = count := (Codec.encode_iff.mp enc).1.1
  obtain ⟨size, result, order⟩ := advance_fold p d ⟨h, true⟩ xs last
  exact ⟨xs, enc, len ▸ size, result, by simpa using order⟩

theorem endpoint_conflict (h : Head) (e : Endpoint) (forward : h.count ≤ e.k)
    (bridge : Option ByteArray) (bad : Contradiction h e) :
    link p d h e forward bridge = .conflict none := by
  unfold link
  rw [if_pos bad]; rfl

/-- A successful bridge supplies an ordered opening of exactly the
missing part of the history. No skipped record or signature is needed. -/
theorem bridged (h : Head) (e : Endpoint) (forward : h.count ≤ e.k)
    (bridge : Option ByteArray) (ok : link p d h e forward bridge = .bridged) :
    h.count < e.k ∧ h.nextOrdinal + (e.k - h.count) ≤ e.ordinal ∧
    ∃ input xs, bridge = some input ∧
      ((skipEntry p).many (e.k - h.count)).encode xs = some (ofArray input) ∧
      run d h.count h.commitment (xs.map claim) = e.before ∧ Ordered p h.nextOrdinal e.ordinal xs := by
  unfold link at ok
  split at ok <;> try contradiction
  next room =>
    split at ok
    · split at ok <;> contradiction
    next later =>
      refine ⟨by omega, Nat.le_of_not_gt (fun lt => room (.inl lt)), ?_⟩
      cases bridge with
      | none => contradiction
      | some input =>
        cases hs : scan p d h (e.k - h.count) input with
        | none => simp [check, classify, hs] at ok
        | some s =>
          obtain ⟨xs, enc, _, eq, ord⟩ := scan_run p d h _ input s hs e.ordinal
          simp [check, classify, hs, eq] at ok
          split at ok <;> try contradiction
          rename_i _ classified
          split at classified <;> try contradiction
          split at classified <;> try contradiction
          next equal ordered => exact ⟨input, xs, rfl, enc, equal, ord.mp ordered⟩

/-- A conflict requiring the supplied bytes is equivalent to an exactly
framed opening of the signed predecessor that fails strict order. -/
theorem order_conflict (h : Head) (e : Endpoint) (later : h.count < e.k)
    (room : ¬ Contradiction h e) (input : ByteArray) :
    link p d h e (Nat.le_of_lt later) (some input) = .conflict (some input) ↔
    ∃ xs, ((skipEntry p).many (e.k - h.count)).encode xs = some (ofArray input) ∧
      run d h.count h.commitment (xs.map claim) = e.before ∧ ¬ Ordered p h.nextOrdinal e.ordinal xs := by
  unfold link
  rw [if_neg room, if_neg (Nat.ne_of_gt later)]
  change check p d h e input = _ ↔ _
  constructor
  · intro bad
    cases hs : scan p d h (e.k - h.count) input with
    | none => simp [check, classify, hs] at bad
    | some s =>
      obtain ⟨xs, enc, _, eq, ord⟩ := scan_run p d h _ input s hs e.ordinal
      refine ⟨xs, enc, ?_⟩
      simp [check, classify, hs, eq] at bad
      split at bad <;> try contradiction
      rename_i _ classified
      split at classified <;> try contradiction
      split at classified <;> try contradiction
      next equal unordered => exact ⟨equal, fun a => unordered (ord.mpr a)⟩
  · rintro ⟨xs, enc, eq, ord⟩
    let s := xs.foldl (advance p d) ⟨h, true⟩
    have hs : scan p d h (e.k - h.count) input = some s := by
      rw [scan, foldBridgeM_eq]
      exact foldBridge_iff.mpr ⟨xs, enc, rfl⟩
    obtain ⟨_, result, order⟩ := advance_fold p d ⟨h, true⟩ xs e.ordinal
    have before : s.head.commitment = e.before := result.trans eq
    have failed : ¬ s.fits e.ordinal := fun a => ord (order.mp a).2
    simp [check, classify, hs, before, failed]

/-- An endpoint conflict can be replayed without any supplied bytes.
Otherwise the exact input suffices, and omitting it leaves a gap. -/
theorem link_replay (h : Head) (e : Endpoint) (forward : h.count ≤ e.k)
    (bridge proof : Option ByteArray) (bad : link p d h e forward bridge = .conflict proof) :
    link p d h e forward proof = .conflict proof ∧
      (proof.isSome → proof = bridge ∧ link p d h e forward none = .gap) := by
  by_cases alone : Contradiction h e
  · rw [endpoint_conflict p d h e forward bridge alone] at bad
    cases bad
    exact ⟨endpoint_conflict p d h e forward none alone, by simp⟩
  unfold link at bad ⊢
  rw [if_neg alone] at bad ⊢
  by_cases direct : e.k = h.count
  · rw [if_pos direct] at bad
    split at bad <;> contradiction
  simp only [if_neg direct, if_neg alone] at bad ⊢
  cases bridge with
  | none => contradiction
  | some input =>
    have same : proof = some input := by
      simp [check] at bad
      split at bad <;> try contradiction
      exact (Link.conflict.inj bad).symm
    subst proof
    exact ⟨bad, fun _ => ⟨rfl, rfl⟩⟩

end Deterministic
end Cylor.History
