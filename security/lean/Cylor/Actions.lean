/-
One application of the compact transport. The first accepted use of an
identifier emits its signed action. Every acceptance advances the transport
exactly as Compact.step says, even when it emits nothing.
-/
import Cylor.Failure
import Std.Data.HashSet.Lemmas

namespace Cylor.Crypto.V3.Actions

structure Domain where
  chain : Bytes
  application : Bytes

structure Action where
  identifier : Bytes
  body : Bytes

-- ASCII "chain-application" and "action".
def contextLabel : Bytes := [99, 104, 97, 105, 110, 45, 97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110]
def actionLabel : Bytes := [97, 99, 116, 105, 111, 110]

def Domain.context (d : Domain) := F contextLabel [d.chain, d.application]
def Action.message (a : Action) := F actionLabel [a.identifier, a.body]

structure Transaction where
  action : Action
  payload : Bytes

/-- One pinned root in one fixed domain. Hashing selects a bucket.
Membership compares whole identifiers, including their lengths. -/
structure State where
  domain : Domain
  transport : Compact.State
  consumed : Std.HashSet Bytes

def State.init (domain : Domain) (key : Bytes) : State :=
  ⟨domain, .init key, ∅⟩

structure Receipt where
  verdict : Compact.Accepted
  effect : Option Action

/-- The only value to commit, all at once. -/
structure Commit where
  state : State
  receipt : Receipt

private def accept (st : State) (a : Action) (v : Compact.Accepted)
    (next : Compact.State) : Commit :=
  let (used, consumed) := st.consumed.containsThenInsert a.identifier
  ⟨⟨st.domain, next, consumed⟩, ⟨v, if used then none else some a⟩⟩

private def check {m : Type → Type} [Monad m] (hashes : Hashes m) (st : State) (t : Transaction) :=
  Compact.step hashes st.transport st.domain.context t.action.message t.payload

/-- A refusal returns no commit. Failure propagates through the provider's
monad before there is a verdict. The sender supplies neither signed frame. -/
def step {m : Type → Type} [Monad m] (hashes : Hashes m) (st : State) (t : Transaction) :
    m (Option Commit) := do
  let (verdict, next) ← check hashes st t
  return verdict.map fun v => accept st t.action v next

/-- A block snapshot for replay and restoration. The accepted receipts
are newest first. Only the state is needed to check another transaction. -/
structure Snapshot where
  state : State
  receipts : List Receipt

def Snapshot.init (d : Domain) (key : Bytes) : Snapshot := ⟨.init d key, []⟩

def Snapshot.record (s : Snapshot) : Option Commit → Snapshot
  | none => s
  | some c => ⟨c.state, c.receipt :: s.receipts⟩

def Snapshot.effectIds (s : Snapshot) : List Bytes :=
  s.receipts.filterMap fun r => r.effect.map Action.identifier

/-- Decide refusal before consuming the state. This lets a linear replay
reuse the bucket array on acceptance when no checkpoint shares it. -/
def advance {m : Type → Type} [Monad m] (hashes : Hashes m) (s : Snapshot) (t : Transaction) :
    m Snapshot := do
  let ⟨st, receipts⟩ := s
  let (verdict, next) ← check hashes st t
  return match verdict with
  | none => ⟨st, receipts⟩
  | some v =>
    let c := accept st t.action v next
    ⟨c.state, c.receipt :: receipts⟩

theorem advance_eq {m : Type → Type} [Monad m] [LawfulMonad m] (hashes : Hashes m)
    (s : Snapshot) (t : Transaction) :
    advance hashes s t = (do return s.record (← step hashes s.state t) : m Snapshot) := by
  simp only [advance, step, bind_assoc, pure_bind]
  congr 1
  funext ⟨v, next⟩
  cases v <;> rfl

def replay {m : Type → Type} [Monad m] (hashes : Hashes m) (s : Snapshot)
    (ts : List Transaction) : m Snapshot :=
  ts.foldlM (advance hashes) s

/-- A transport failure produces neither a refusal nor a commit. -/
theorem step_failed (hashes : Hashes Option) {st : State} {t : Transaction}
    (failed : Compact.step hashes st.transport st.domain.context t.action.message t.payload = none) :
    step hashes st t = none := by
  simp [step, check, failed]

/-- The same provider may throw at any point. No partial snapshot
comes back on error, even if earlier transactions succeeded. -/
theorem replay_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (s : Snapshot) (ts : List Transaction) (w : σ) :
    (∃ e w', replay provider s ts w = .error e w') ∨
      ∃ w', replay provider s ts w = .ok (replay hashes s ts) w' := by
  induction ts generalizing s w with
  | nil => exact .inr ⟨w, rfl⟩
  | cons t ts ih =>
    let R := throwing ε σ
    have h : R.rel (advance provider s t) (advance hashes s t) := by
      unfold advance check
      exact R.bind (Compact.step_related R (throwing_providers same) _ _ _ _) fun _ => R.pure _
    exact R.bind h (fun _ => ih _) w

section Deterministic

variable (hashes : Hashes Id) (st : State) (t : Transaction)

/-- Refusal leaves every part of the snapshot alone. -/
theorem step_refused
    (refused : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = none) : step hashes st t = none := by
  simp [step, check, refused]

/-- A fresh identifier takes effect with the exact transport verdict and state. -/
theorem step_fresh {v : Compact.Accepted}
    (valid : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = some v) (fresh : t.action.identifier ∉ st.consumed) :
    step hashes st t = some
      ⟨⟨st.domain, (Compact.step hashes st.transport st.domain.context t.action.message t.payload).2,
        st.consumed.insert t.action.identifier⟩, ⟨v, some t.action⟩⟩ := by
  simp [step, check, valid, accept, ← Std.HashSet.mem_iff_contains, fresh]

-- Lean 4.15 gives membership lemmas for insert. Here we need the
-- stronger fact that a hit returns the original table, bucket for bucket.
private theorem insert_used (s : Std.HashSet Bytes) (k : Bytes) (mem : k ∈ s) :
    s.insert k = s := by
  have h := Std.HashSet.mem_iff_contains.mp mem
  apply congrArg Std.HashSet.mk
  apply congrArg Std.HashMap.mk
  apply Subtype.ext
  simp only [Std.HashSet.insert, Std.HashMap.insertIfNew, Std.DHashMap.insertIfNew,
    Std.DHashMap.Internal.Raw₀.insertIfNew, Std.HashSet.contains, Std.HashMap.contains,
    Std.DHashMap.contains, Std.DHashMap.Internal.Raw₀.contains] at h ⊢
  rw [if_pos h]

/-- Even a duplicate can replace the held certificates. -/
theorem step_duplicate {v : Compact.Accepted}
    (valid : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = some v) (used : t.action.identifier ∈ st.consumed) :
    step hashes st t = some
      ⟨⟨st.domain, (Compact.step hashes st.transport st.domain.context t.action.message t.payload).2,
        st.consumed⟩, ⟨v, none⟩⟩ := by
  simp [step, check, valid, accept, ← Std.HashSet.mem_iff_contains, used, insert_used _ _ used]

/-- Projecting a commit back to the transport recovers its whole answer.
The application domain stays pinned. -/
theorem step_transport {c : Commit} (committed : step hashes st t = some c) :
    Compact.step hashes st.transport st.domain.context t.action.message t.payload =
      (some c.receipt.verdict, c.state.transport) ∧ c.state.domain = st.domain := by
  simp [step, check] at committed
  obtain ⟨v, valid, rfl⟩ := Option.map_eq_some'.mp committed
  exact ⟨Prod.ext valid rfl, rfl⟩

private theorem decode_pair {label x y : Bytes} (fits : Fits (F label [x, y])) :
    Wire.decodeFrame (F label [x, y]) = some (label, [x, y]) := by
  simp only [Fits, F, fields, B, List.length_append, be_length] at fits
  rw [Wire.frame_iff, Wire.encodeFrame, if_pos]
  · simp [Fits, List.mem_cons]
    omega

/-- Both frames of every accepted signature decode exactly, including
the field boundaries. This also covers acceptances with no effect. -/
theorem step_signed {c : Commit} (committed : step hashes st t = some c) :
    verify hashes st.transport.key st.domain.context t.action.message
      c.receipt.verdict.signature = some c.receipt.verdict.address ∧
    Wire.decodeFrame st.domain.context =
      some (contextLabel, [st.domain.chain, st.domain.application]) ∧
    Wire.decodeFrame t.action.message =
      some (actionLabel, [t.action.identifier, t.action.body]) := by
  have valid := (step_transport hashes st t committed).1
  have verified := Compact.compact_detached hashes (congrArg Prod.fst valid)
  obtain ⟨_, _, _, _, _, _, typed, _⟩ := (verify_iff hashes).mp verified
  have fits := verifyFrom_fits _ _ _ _ _ _ _ _ typed
  exact ⟨verified, decode_pair fits.1, decode_pair fits.2⟩

/-- Starting the new branch at the saved snapshot restores the complete
result of replay from the beginning, including all earlier receipts. -/
theorem replay_append (s : Snapshot) (before after : List Transaction) :
    replay hashes s (before ++ after) = replay hashes (replay hashes s before) after := by
  simp [replay]

/-- The receipts account for exactly the consumed set, with no repeat. -/
def Snapshot.Consistent (s : Snapshot) : Prop :=
  (∀ k, k ∈ s.state.consumed ↔ k ∈ s.effectIds) ∧ s.effectIds.Nodup

private theorem record_consistent (s : Snapshot) (h : s.Consistent) :
    (s.record (step hashes s.state t)).Consistent := by
  cases valid : (Compact.step hashes s.state.transport s.state.domain.context
      t.action.message t.payload).1 with
  | none =>
    rw [step_refused hashes _ _ valid]
    exact h
  | some v =>
    by_cases used : t.action.identifier ∈ s.state.consumed
    · rw [step_duplicate hashes _ _ valid used]
      exact h
    · rw [step_fresh hashes _ _ valid used]
      refine ⟨fun k => ?_, List.nodup_cons.mpr ⟨mt (h.1 _).mpr used, h.2⟩⟩
      change k ∈ s.state.consumed.insert t.action.identifier ↔ k ∈ t.action.identifier :: s.effectIds
      rw [Std.HashSet.mem_insert, beq_iff_eq, h.1 k, List.mem_cons, eq_comm]

/-- Continue from any consistent checkpoint, including a restored fork. -/
theorem replay_consistent (s : Snapshot) (ts : List Transaction) (h : s.Consistent) :
    (replay hashes s ts).Consistent := by
  induction ts generalizing s with
  | nil => exact h
  | cons tx ts ih =>
    apply ih
    rw [advance_eq]
    exact record_consistent hashes tx s h

/-- **At most once per identifier in any history.** No restriction on
payloads, cuts, signing positions, action bodies or their order. -/
theorem replay_once (d : Domain) (key : Bytes) (ts : List Transaction) :
    (replay hashes (Snapshot.init d key) ts).effectIds.Nodup :=
  (replay_consistent hashes (Snapshot.init d key) ts ⟨by simp [Snapshot.init, State.init,
    Snapshot.effectIds], List.nodup_nil⟩).2

end Deterministic

end Cylor.Crypto.V3.Actions
