/-
History revision 2. Authenticate both records under the same key and
application. Never use a peer's summary as a comparison endpoint.
-/
import Cylor.Bridge
import Cylor.Publisher

namespace Cylor.History

open Wire

open Reader (Head Endpoint Record Evidence)

/-- The caller pins the profile, root identifier, application and v3
verifier together. verify must authenticate the entire decoded signature
on the supplied context and document under that same public key. -/
structure Verifier (m : Type → Type) where
  profile : Profile
  domain : DomainM m
  verify : Bytes → Bytes → Signature → m Bool

inductive Inspection where
  | invalid
  | impossible
  | verified (endpoint : Endpoint)

variable {m : Type → Type} [Monad m]

def initialHead (d : DomainM m) : m Head := do
  return ⟨0, ← d.hash (F Publisher.initLabel [d.root, d.app]), 0⟩

/-- Check the signed U384 before applying the ordinal bound. Only a
successful signature check authenticates the address in the package. -/
def inspect (v : Verifier m) (r : Record) : m Inspection := do
  let some pkg := (historyPackage v.profile).decode r.package | return .invalid
  let d := v.domain
  let x := context d pkg.index pkg.before
  let doc := r.document
  unless d.root.length = 64 ∧ Fits d.app ∧ Fits x ∧ Fits doc do return .invalid
  unless ← v.verify x doc pkg.sig do return .invalid
  if pkg.index = 0 then
    unless pkg.before = (← initialHead d).commitment do return .invalid
  let pos := ordinal v.profile pkg.sig.address
  if pkg.index > pos then return .impossible
  let digest ← d.hash (documentInput d x doc)
  let c ← d.hash (stepInput d pkg.index pkg.before ⟨pathEnc pkg.sig.address, digest⟩)
  return .verified ⟨pkg.index, pkg.before, c, pos⟩

inductive Comparison where
  | agree
  | conflict (proof : Option ByteArray)
  | inconclusive

def Link.comparison : Link → Comparison
  | .linked | .bridged => .agree
  | .conflict proof => .conflict proof
  | .gap | .bad_bridge => .inconclusive

/-- Bridge entries always run from low to high. At the same index only
the logical heads matter, even if the signatures or extra bytes differ. -/
def compareEndpoints (p : Profile) (d : DomainM m) (a b : Endpoint)
    (bridge : Option ByteArray) : m Comparison :=
  if lt : a.k < b.k then
    Link.comparison <$> link p d a.after b lt bridge
  else if gt : b.k < a.k then
    Link.comparison <$> link p d b.after a gt bridge
  else pure (if a.after = b.after then .agree else .conflict none)

def compare (v : Verifier m) (left right : Record) (bridge : Option ByteArray := none) :
    m Comparison := do
  let .verified a ← inspect v left | return .inconclusive
  let .verified b ← inspect v right | return .inconclusive
  compareEndpoints v.profile v.domain a b bridge

def evidence (left right : Record) : Comparison → Option Evidence
  | .conflict proof => some ⟨left, right, proof.map ofArray⟩
  | _ => none

section Deterministic

variable (p : Profile) (d : Domain) (v : Verifier Id)

private theorem compare_eq (left right : Record) (bridge : Option ByteArray) :
    compare v left right bridge =
      match inspect v left, inspect v right with
      | .verified a, .verified b => compareEndpoints v.profile v.domain a b bridge
      | _, _ => Comparison.inconclusive := by
  cases hl : inspect v left <;> cases hr : inspect v right <;> simp [compare, hl, hr]

theorem same_index (a b : Endpoint) (bridge : Option ByteArray) (same : a.k = b.k) :
    compareEndpoints p d a b bridge = (if a.after = b.after then .agree else .conflict none) := by
  simp [compareEndpoints, same]

/-- Swapping the signed records preserves both the verdict and the
choice of bridge bytes to retain. The bridge itself is never reversed. -/
theorem compare_swap (left right : Record) (bridge : Option ByteArray) :
    compare v left right bridge = compare v right left bridge := by
  rw [compare_eq, compare_eq]
  cases inspect v left <;> cases inspect v right <;> try rfl
  next a b =>
    rcases Nat.lt_trichotomy a.k b.k with lt | eq | gt
    · simp [compareEndpoints, lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    · simp [compareEndpoints, eq, eq_comm (a := a.after)]
    · simp [compareEndpoints, gt, Nat.not_lt_of_ge (Nat.le_of_lt gt)]

/-- At a common height, two openings from the same logical start
either coincide or exhibit a collision in their actual step frames.
An opening can include skip claims and entails no signature coverage. -/
theorem agreement_binding (left right : Record) (bridge : Option ByteArray) (a b : Endpoint)
    (hl : inspect v left = .verified a) (hr : inspect v right = .verified b)
    (same : a.k = b.k) (agree : compare v left right bridge = .agree)
    (start : Nat) (c c' : Bytes) (xs ys : List Claim)
    (heightL : start + xs.length = a.after.count) (heightR : start + ys.length = b.after.count)
    (fitsL : fitsRun v.domain start c xs) (fitsR : fitsRun v.domain start c' ys)
    (openL : run v.domain start c xs = a.commitment)
    (openR : run v.domain start c' ys = b.commitment) :
    (c = c' ∧ xs = ys) ∨
    ∃ l ∈ frames v.domain start c xs, ∃ r ∈ frames v.domain start c' ys, Collision v.domain l r := by
  rw [compare_eq, hl, hr] at agree
  change compareEndpoints _ _ a b bridge = _ at agree
  rw [same_index _ _ a b bridge same] at agree
  split at agree <;> try contradiction
  next heads =>
    apply history_binding _ _ _ _ _ _ _ fitsL fitsR
    · exact openL.trans ((congrArg Head.commitment heads).trans openR.symm)
    · rw [heads] at heightL
      exact Nat.add_left_cancel (heightL.trans heightR.symm)

private theorem compareEndpoints_replay (a b : Endpoint) (bridge proof : Option ByteArray)
    (bad : compareEndpoints p d a b bridge = .conflict proof) :
    compareEndpoints p d a b proof = .conflict proof ∧
      (proof.isSome → proof = bridge ∧ compareEndpoints p d a b none = .inconclusive) := by
  have forward (h e) (lt : Head.count h ≤ Endpoint.k e)
      (conflict : Link.comparison (link p d h e lt bridge) = .conflict proof) :
      Link.comparison (link p d h e lt proof) = .conflict proof ∧
        (proof.isSome → proof = bridge ∧ Link.comparison (link p d h e lt none) = .inconclusive) := by
    cases eq : link p d h e lt bridge <;> rw [eq] at conflict <;> try contradiction
    cases conflict
    obtain ⟨replay, needed⟩ := link_replay p d h e lt _ _ eq
    rw [replay]
    exact ⟨rfl, fun s => ⟨(needed s).1, by rw [(needed s).2]; rfl⟩⟩
  unfold compareEndpoints at bad ⊢
  split
  · next lt =>
    rw [dif_pos lt] at bad
    exact forward a.after b lt bad
  · next ge =>
    rw [dif_neg ge] at bad
    split
    · next gt =>
      rw [dif_pos gt] at bad
      exact forward b.after a gt bad
    · next le =>
      rw [dif_neg le] at bad
      split at bad <;> try contradiction
      cases bad
      simp_all

/-- The exact tuple emitted for any conflict reproduces it. If that
tuple includes a bridge, taking it out makes comparison inconclusive. -/
theorem evidence_replay (left right : Record) (bridge : Option ByteArray) (ev : Evidence)
    (saved : evidence left right (compare v left right bridge) = some ev) :
    compare v ev.first ev.second (ev.bridge.map toArray) = .conflict (ev.bridge.map toArray) ∧
      (ev.bridge.isSome → ev.bridge.map toArray = bridge ∧
        compare v ev.first ev.second none = .inconclusive) := by
  cases bad : compare v left right bridge <;> rw [bad] at saved <;> try contradiction
  cases saved
  rw [compare_eq] at bad
  rw [compare_eq, compare_eq]
  rename_i proof
  dsimp only
  cases hl : inspect v left <;> cases hr : inspect v right <;> rw [hl, hr] at bad <;> try contradiction
  have replay := compareEndpoints_replay v.profile v.domain _ _ _ _ bad
  cases proof <;> simpa [bytes_roundtrip] using replay

end Deterministic
end Cylor.History
