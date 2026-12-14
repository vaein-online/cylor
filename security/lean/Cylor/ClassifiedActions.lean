/-
Remember the first accepted body for each signed identifier. The
projection below compares every commit and replay with Cylor.Actions.
-/
import Cylor.Actions

namespace Cylor.Crypto.V3.Actions.Classified

inductive Classification where
  | first
  | retry
  | conflict

structure State where
  domain : Domain
  transport : Compact.State
  /-- Each exact identifier maps to its first accepted body. -/
  bindings : Std.HashMap Bytes Bytes

def binding (identifier : Bytes) (entries : Std.HashMap Bytes Bytes) : Option Bytes :=
  entries[identifier]?

structure Receipt extends Actions.Receipt where
  classification : Classification

structure Commit where
  state : State
  receipt : Receipt

private def accept (st : State) (a : Action) (v : Compact.Accepted)
    (next : Compact.State) : Commit :=
  match binding a.identifier st.bindings with
  | none => ⟨⟨st.domain, next, st.bindings.insert a.identifier a.body⟩, ⟨⟨v, some a⟩, .first⟩⟩
  | some body =>
    ⟨{ st with transport := next }, ⟨⟨v, none⟩, if a.body = body then .retry else .conflict⟩⟩

/-- Only an acceptance reaches the binding lookup. -/
def step {m : Type → Type} [Monad m] (hashes : Hashes m) (st : State) (t : Transaction) :
    m (Option Commit) := do
  let (verdict, next) ← Compact.step hashes st.transport st.domain.context
    t.action.message t.payload
  return verdict.map fun v => accept st t.action v next

structure Snapshot where
  state : State
  receipts : List Receipt

def Snapshot.init (d : Domain) (key : Bytes) : Snapshot := ⟨⟨d, .init key, ∅⟩, []⟩

def Snapshot.record (s : Snapshot) : Option Commit → Snapshot
  | none => s
  | some c => ⟨c.state, c.receipt :: s.receipts⟩

/-- Release the previous snapshot before updating an unshared index. -/
def advance {m : Type → Type} [Monad m] (hashes : Hashes m) (s : Snapshot) (t : Transaction) :
    m Snapshot := do
  let ⟨st, receipts⟩ := s
  let (verdict, next) ← Compact.step hashes st.transport st.domain.context
    t.action.message t.payload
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

theorem step_failed (hashes : Hashes Option) {st : State} {t : Transaction}
    (failed : Compact.step hashes st.transport st.domain.context t.action.message t.payload = none) :
    step hashes st t = none := by
  simp [step, failed]

section Related

variable {m n : Type → Type} [Monad m] [Monad n] (R : Related m n) {h : Hashes m}
  {k : Hashes n} (same : R.Providers h k)
include same

theorem step_related (st : State) (t : Transaction) :
    R.rel (step h st t) (step k st t) :=
  R.bind (Compact.step_related R same _ _ _ _) fun _ => R.pure _

theorem replay_related (s : Snapshot) (ts : List Transaction) :
    R.rel (replay h s ts) (replay k s ts) := by
  induction ts generalizing s with
  | nil => exact R.pure _
  | cons t ts ih =>
    have hstep : R.rel (advance h s t) (advance k s t) := by
      unfold advance
      exact R.bind (Compact.step_related R same _ _ _ _) fun _ => R.pure _
    exact R.bind hstep fun _ => ih _

end Related

/-! ## Forget the bodies and the classification -/

/-- Forget the body by comparing just the domain of the map to the
consumed set. No reconstruction or traversal in the executable rule. -/
def State.Projects (st : State) (u : Actions.State) : Prop :=
  st.domain = u.domain ∧ st.transport = u.transport ∧
    ∀ k, k ∈ st.bindings ↔ k ∈ u.consumed

def Commit.Projects (c : Commit) (u : Actions.Commit) : Prop :=
  c.state.Projects u.state ∧ c.receipt.toReceipt = u.receipt

def Snapshot.Projects (s : Snapshot) (u : Actions.Snapshot) : Prop :=
  s.state.Projects u.state ∧ s.receipts.map Receipt.toReceipt = u.receipts

variable (hashes : Hashes Id)

theorem step_refused (st : State) (t : Transaction)
    (refused : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = none) : step hashes st t = none := by
  simp [step, refused]

/-- The commit for any valid transport step from an arbitrary checkpoint. -/
theorem step_accepted (st : State) (t : Transaction) {v : Compact.Accepted}
    (valid : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = some v) :
    let next := (Compact.step hashes st.transport st.domain.context t.action.message t.payload).2
    step hashes st t = some (match binding t.action.identifier st.bindings with
      | none => ⟨⟨st.domain, next, st.bindings.insert t.action.identifier t.action.body⟩,
          ⟨⟨v, some t.action⟩, .first⟩⟩
      | some body => ⟨{ st with transport := next },
          ⟨⟨v, none⟩, if t.action.body = body then .retry else .conflict⟩⟩) := by
  simp [step, valid, accept]

/-- The same refusals, verdicts, effects and transport updates, regardless
of the order of either index. -/
theorem step_forget {st : State} {u : Actions.State} (same : st.Projects u) (t : Transaction) :
    Option.Rel Commit.Projects (step hashes st t) (Actions.step hashes u t) := by
  rcases st with ⟨d, root, ids⟩
  rcases u with ⟨d', root', used⟩
  obtain ⟨rfl, rfl, keys⟩ := same
  cases valid : (Compact.step hashes root d.context t.action.message t.payload).1 with
  | none =>
    rw [step_refused hashes _ _ valid, Actions.step_refused hashes _ _ valid]
    exact .none
  | some v =>
    have mem := (keys t.action.identifier).symm
    rw [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?] at mem
    change t.action.identifier ∈ used ↔ (binding t.action.identifier ids).isSome at mem
    cases prior : binding t.action.identifier ids with
    | none =>
      have fresh : t.action.identifier ∉ used := mt mem.mp (by rw [prior]; decide)
      rw [Actions.step_fresh hashes _ _ valid fresh]
      simp only [step, Id.bind_eq, Id.pure_eq, valid, Option.map_some, accept, prior]
      refine .some ⟨⟨rfl, rfl, fun k => ?_⟩, rfl⟩
      change k ∈ ids.insert t.action.identifier t.action.body ↔ k ∈ used.insert t.action.identifier
      rw [Std.HashMap.mem_insert, Std.HashSet.mem_insert, keys]
    | some body =>
      have hit : t.action.identifier ∈ used := mem.mpr (by rw [prior]; rfl)
      rw [Actions.step_duplicate hashes _ _ valid hit]
      simp only [step, Id.bind_eq, Id.pure_eq, valid, Option.map_some, accept, prior]
      exact .some ⟨⟨rfl, rfl, keys⟩, rfl⟩

/-- Projection commutes with replay from any matching checkpoints. -/
theorem replay_forget {s : Snapshot} {u : Actions.Snapshot} (same : s.Projects u)
    (ts : List Transaction) : (replay hashes s ts).Projects (Actions.replay hashes u ts) := by
  induction ts generalizing s u with
  | nil => exact same
  | cons t ts ih =>
    apply ih
    rw [advance_eq, Actions.advance_eq]
    change (s.record (step hashes s.state t)).Projects (u.record (Actions.step hashes u.state t))
    have h := step_forget hashes same.1 t
    cases e : step hashes s.state t <;> cases f : Actions.step hashes u.state t <;>
      rw [e, f] at h <;> cases h
    · exact same
    · rename_i pair
      exact ⟨pair.1, by simp [Snapshot.record, Actions.Snapshot.record, pair.2, same.2]⟩

/-- The ordered effects name exactly the bound keys, each at most once. -/
theorem replay_once (d : Domain) (key : Bytes) (ts : List Transaction) :
    let s := replay hashes (.init d key) ts
    let ids := s.receipts.filterMap fun r => r.effect.map Action.identifier
    (∀ k, k ∈ s.state.bindings ↔ k ∈ ids) ∧ ids.Nodup := by
  have pr := replay_forget hashes (s := .init d key) (u := .init d key)
    ⟨⟨rfl, rfl, by simp [Snapshot.init, Actions.Snapshot.init, Actions.State.init]⟩, rfl⟩ ts
  have consistent := Actions.replay_consistent hashes (.init d key) ts
    ⟨by simp [Actions.Snapshot.init, Actions.State.init, Actions.Snapshot.effectIds], List.nodup_nil⟩
  have eq := consistent.1
  have nodup := consistent.2
  simp only [Actions.Snapshot.effectIds, ← pr.2, List.filterMap_map, Function.comp_def] at eq nodup
  exact ⟨fun k => (pr.1.2.2 k).trans (eq k), nodup⟩

theorem replay_append (s : Snapshot) (before after : List Transaction) :
    replay hashes s (before ++ after) = replay hashes (replay hashes s before) after := by
  simp [replay]

/-! ## Which signed bytes determine a classification? -/

/-- Scan in chain order using only the transport. Stop at the first
acceptance for this identifier, skipping refusals even for that identifier. -/
def firstBody (d : Domain) (identifier : Bytes) (st : Compact.State) :
    List Transaction → Option Bytes
  | [] => none
  | t :: ts =>
    let result := Compact.step hashes st d.context t.action.message t.payload
    if result.1.isSome ∧ identifier = t.action.identifier then some t.action.body
    else firstBody d identifier result.2 ts

/-- Any suffix, from any checkpoint. A binding already present wins
over every transaction in the suffix. -/
theorem replay_binding (s : Snapshot) (ts : List Transaction) (identifier : Bytes) :
    binding identifier (replay hashes s ts).state.bindings =
      (binding identifier s.state.bindings).or
        (firstBody hashes s.state.domain identifier s.state.transport ts) := by
  induction ts generalizing s with
  | nil => simp [replay, firstBody]
  | cons t ts ih =>
    change binding identifier (replay hashes (advance hashes s t) ts).state.bindings = _
    rw [advance_eq]
    change binding identifier (replay hashes (s.record (step hashes s.state t)) ts).state.bindings = _
    rw [ih, firstBody]
    cases valid : (Compact.step hashes s.state.transport s.state.domain.context
        t.action.message t.payload).1 with
    | none =>
      rw [step_refused hashes _ _ valid, Compact.step_refused hashes valid]
      simp [Snapshot.record]
    | some v =>
      cases prior : binding t.action.identifier s.state.bindings <;>
        by_cases eq : identifier = t.action.identifier <;>
        simp [step, valid, accept, prior, Snapshot.record, eq] <;>
        simp only [binding, Std.HashMap.getElem?_insert, beq_iff_eq]
      · simp
      · rw [if_neg (Ne.symm eq)]

/-- At every position in a history, the first transport acceptance in
the prefix determines the entire commit for the next accepted action. -/
theorem replay_classification (d : Domain) (key : Bytes) (before : List Transaction)
    (t : Transaction) {st : State} {v : Compact.Accepted}
    (reached : (replay hashes (.init d key) before).state = st)
    (valid : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = some v) :
    let next := (Compact.step hashes st.transport st.domain.context t.action.message t.payload).2
    step hashes st t = some (match firstBody hashes d t.action.identifier (.init key) before with
      | none => ⟨⟨st.domain, next, st.bindings.insert t.action.identifier t.action.body⟩, ⟨⟨v, some t.action⟩, .first⟩⟩
      | some body => ⟨{ st with transport := next },
          ⟨⟨v, none⟩, if t.action.body = body then .retry else .conflict⟩⟩) := by
  have prior := replay_binding hashes (.init d key) before t.action.identifier
  rw [reached] at prior
  simp [Snapshot.init, binding] at prior
  rw [step_accepted hashes st t valid]
  simp [binding, prior]

/-- Retry of the original bytes after any intervening history, including
one or more accepted conflicts under this very identifier. -/
theorem retry_after (s : Snapshot) (between : List Transaction) (t : Transaction)
    {st : State} {v : Compact.Accepted}
    (original : binding t.action.identifier s.state.bindings = some t.action.body)
    (reached : (replay hashes s between).state = st)
    (valid : (Compact.step hashes st.transport st.domain.context t.action.message t.payload).1
      = some v) :
    let next := (Compact.step hashes st.transport st.domain.context t.action.message t.payload).2
    step hashes st t = some ⟨{ st with transport := next }, ⟨⟨v, none⟩, .retry⟩⟩ := by
  have prior := replay_binding hashes s between t.action.identifier
  rw [reached, original] at prior
  simp [step, valid, accept, prior]

end Cylor.Crypto.V3.Actions.Classified
