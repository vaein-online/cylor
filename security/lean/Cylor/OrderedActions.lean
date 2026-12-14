/-
Two applications of the persistent index. Compare complete checkpoints
with the existing hash rules, including receipt order on both sides.
-/
import Cylor.ActionIndex
import Cylor.ClassifiedActions

namespace Cylor.Crypto.V3.Actions.Ordered
open ActionIndex

structure Rule (β ρ : Type) where
  value : Action → β
  receipt : Compact.Accepted → Action → Option β → ρ

def consumed : Rule Unit Receipt where
  value _ := ()
  receipt v a old := ⟨v, if old.isSome then none else some a⟩

def classified : Rule Bytes Classified.Receipt where
  value := Action.body
  receipt v a old := match old with
    | none => ⟨⟨v, some a⟩, .first⟩
    | some body => ⟨⟨v, none⟩, if a.body = body then .retry else .conflict⟩

structure Snapshot (β ρ : Type) where
  domain : Domain
  transport : Compact.State
  index : Index β
  receipts : List ρ

variable {β ρ : Type} (rule : Rule β ρ)

def Snapshot.init (d : Domain) (key : Bytes) : Snapshot β ρ :=
  ⟨d, .init key, .empty, []⟩

private def accept (s : Snapshot β ρ) (a : Action) (v : Compact.Accepted)
    (next : Compact.State) : Snapshot β ρ :=
  let (old, index) := s.index.install a.identifier (rule.value a)
  ⟨s.domain, next, index, rule.receipt v a old :: s.receipts⟩

/-- A successful step returns the whole checkpoint to commit. No index
operation happens until verification accepts. -/
def step {m : Type → Type} [Monad m] (hashes : Hashes m) (s : Snapshot β ρ) (t : Transaction) :
    m (Option (Snapshot β ρ)) := do
  let (verdict, next) ← Compact.step hashes s.transport s.domain.context t.action.message t.payload
  return verdict.map fun v => accept rule s t.action v next

def advance {m : Type → Type} [Monad m] (hashes : Hashes m) (s : Snapshot β ρ) (t : Transaction) :
    m (Snapshot β ρ) := do
  return (← step rule hashes s t).getD s

def replay {m : Type → Type} [Monad m] (hashes : Hashes m) (s : Snapshot β ρ)
    (ts : List Transaction) : m (Snapshot β ρ) := ts.foldlM (advance rule hashes) s

theorem step_failed (hashes : Hashes Option) {s : Snapshot β ρ} {t : Transaction}
    (failed : Compact.step hashes s.transport s.domain.context t.action.message t.payload = none) :
    step rule hashes s t = none := by simp [step, failed]

theorem replay_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (s : Snapshot β ρ) (ts : List Transaction) (w : σ) :
    (∃ e w', replay rule provider s ts w = .error e w') ∨
      ∃ w', replay rule provider s ts w = .ok (replay rule hashes s ts) w' := by
  induction ts generalizing s w with
  | nil => exact .inr ⟨w, rfl⟩
  | cons t ts ih =>
    let R := throwing ε σ
    have one : R.rel (step rule provider s t) (step rule hashes s t) :=
      R.bind (Compact.step_related R (throwing_providers same) _ _ _ _) fun _ => R.pure _
    have next : R.rel (advance rule provider s t) (advance rule hashes s t) :=
      R.bind one fun _ => R.pure _
    exact R.bind next (fun _ => ih _) w

variable (hashes : Hashes Id)

theorem step_refused (s : Snapshot β ρ) (t : Transaction)
    (refused : (Compact.step hashes s.transport s.domain.context t.action.message t.payload).1
      = none) : step rule hashes s t = none := by simp [step, refused]

theorem replay_append (s : Snapshot β ρ) (before after : List Transaction) :
    replay rule hashes s (before ++ after) =
      replay rule hashes (replay rule hashes s before) after := by simp [replay]

/-- Neither relation mentions insertion order, shape or bucket layout. -/
def SameSet (s : Snapshot Unit Receipt) (u : Actions.Snapshot) : Prop :=
  s.domain = u.state.domain ∧ s.transport = u.state.transport ∧
    (∀ k, (s.index.lookup k).isSome ↔ k ∈ u.state.consumed) ∧ s.receipts = u.receipts

def SameMap (s : Snapshot Bytes Classified.Receipt) (u : Classified.Snapshot) : Prop :=
  s.domain = u.state.domain ∧ s.transport = u.state.transport ∧
    (∀ k, s.index.lookup k = Classified.binding k u.state.bindings) ∧ s.receipts = u.receipts

theorem step_set {s u} (same : SameSet s u) (t : Transaction) :
    Option.Rel SameSet (step consumed hashes s t)
      ((Actions.step hashes u.state t).map fun c => u.record (some c)) := by
  obtain ⟨domain, root, ids, receipts⟩ := same
  cases valid : (Compact.step hashes u.state.transport u.state.domain.context
      t.action.message t.payload).1 with
  | none =>
    rw [step_refused consumed hashes _ _ (by rw [domain, root]; exact valid),
      Actions.step_refused hashes _ _ valid]
    exact .none
  | some v =>
    simp only [step, domain, root, Id.bind_eq, Id.pure_eq, valid, Option.map_some,
      accept, consumed, Index.prior]
    by_cases used : t.action.identifier ∈ u.state.consumed
    · rw [Actions.step_duplicate hashes _ _ valid used, if_pos ((ids _).mpr used)]
      refine .some ⟨rfl, rfl, fun k => ?_, congrArg (List.cons _) receipts⟩
      change ((s.index.install t.action.identifier ()).2.lookup k).isSome ↔ k ∈ u.state.consumed
      rw [Index.lookup_install]
      split
      · subst k
        simp [used]
      · exact ids k
    · rw [Actions.step_fresh hashes _ _ valid used, if_neg (mt (ids _).mp used)]
      refine .some ⟨rfl, rfl, fun k => ?_, congrArg (List.cons _) receipts⟩
      change ((s.index.install t.action.identifier ()).2.lookup k).isSome ↔
        k ∈ u.state.consumed.insert t.action.identifier
      rw [Index.lookup_install, Std.HashSet.mem_insert, beq_iff_eq, eq_comm]
      split
      · rename_i eq
        simp [eq]
      · rename_i diff
        simp [Ne.symm diff, ids]

theorem replay_set {s u} (same : SameSet s u) (ts : List Transaction) :
    SameSet (replay consumed hashes s ts) (Actions.replay hashes u ts) := by
  induction ts generalizing s u with
  | nil => exact same
  | cons t ts ih =>
    apply ih
    rw [Actions.advance_eq]
    change SameSet ((step consumed hashes s t).getD s) (u.record (Actions.step hashes u.state t))
    have pair := step_set hashes same t
    cases e : step consumed hashes s t <;> cases f : Actions.step hashes u.state t <;>
      rw [e, f] at pair <;> cases pair
    · exact same
    · assumption

theorem step_map {s u} (same : SameMap s u) (t : Transaction) :
    Option.Rel SameMap (step classified hashes s t)
      ((Classified.step hashes u.state t).map fun c => u.record (some c)) := by
  obtain ⟨domain, root, ids, receipts⟩ := same
  cases valid : (Compact.step hashes u.state.transport u.state.domain.context
      t.action.message t.payload).1 with
  | none =>
    rw [step_refused classified hashes _ _ (by rw [domain, root]; exact valid),
      Classified.step_refused hashes _ _ valid]
    exact .none
  | some v =>
    simp only [step, domain, root, Id.bind_eq, Id.pure_eq, valid, Option.map_some,
      accept, classified, Index.prior, ids, Classified.step_accepted hashes _ _ valid]
    cases old : Classified.binding t.action.identifier u.state.bindings with
    | none =>
      refine .some ⟨rfl, rfl, fun k => ?_, congrArg (List.cons _) receipts⟩
      change (s.index.install t.action.identifier t.action.body).2.lookup k =
        Classified.binding k (u.state.bindings.insert t.action.identifier t.action.body)
      rw [Index.lookup_install, ids, old, ids]
      unfold Classified.binding
      by_cases eq : k = t.action.identifier
      · simp [eq]
      · simp [Std.HashMap.getElem?_insert, eq, Ne.symm eq]
    | some body =>
      refine .some ⟨rfl, rfl, fun k => ?_, congrArg (List.cons _) receipts⟩
      change (s.index.install t.action.identifier t.action.body).2.lookup k =
        Classified.binding k u.state.bindings
      rw [Index.lookup_install, ids, old, ids]
      split
      · subst k
        rw [old]
        rfl
      · rfl

theorem replay_map {s u} (same : SameMap s u) (ts : List Transaction) :
    SameMap (replay classified hashes s ts) (Classified.replay hashes u ts) := by
  induction ts generalizing s u with
  | nil => exact same
  | cons t ts ih =>
    apply ih
    rw [Classified.advance_eq]
    change SameMap ((step classified hashes s t).getD s)
      (u.record (Classified.step hashes u.state t))
    have pair := step_map hashes same t
    cases e : step classified hashes s t <;> cases f : Classified.step hashes u.state t <;>
      rw [e, f] at pair <;> cases pair
    · exact same
    · assumption

theorem init_set (d : Domain) (key : Bytes) :
    SameSet (.init d key) (.init d key) :=
  ⟨rfl, rfl, by simp [Snapshot.init, Actions.Snapshot.init, Actions.State.init], rfl⟩

theorem init_map (d : Domain) (key : Bytes) :
    SameMap (.init d key) (.init d key) :=
  ⟨rfl, rfl, by simp [Snapshot.init, Classified.Snapshot.init, Classified.binding], rfl⟩

/-- The whole suffix is governed by the first body, even if a conflicting
action updates the certificates before the original action is retried. -/
theorem replay_binding {s u} (same : SameMap s u) (ts : List Transaction) (k : Bytes) :
    (replay classified hashes s ts).index.lookup k =
      (s.index.lookup k).or (Classified.firstBody hashes s.domain k s.transport ts) := by
  rw [(replay_map hashes same ts).2.2.1, Classified.replay_binding, same.2.2.1, same.1, same.2.1]

theorem set_once (d : Domain) (key : Bytes) (ts : List Transaction) :
    let s := replay consumed hashes (.init d key) ts
    (s.receipts.filterMap fun r => r.effect.map Action.identifier).Nodup := by
  have pair := replay_set hashes (init_set d key) ts
  dsimp only
  rw [pair.2.2.2]
  exact Actions.replay_once hashes d key ts

theorem map_once (d : Domain) (key : Bytes) (ts : List Transaction) :
    let s := replay classified hashes (.init d key) ts
    (s.receipts.filterMap fun r => r.effect.map Action.identifier).Nodup := by
  have pair := replay_map hashes (init_map d key) ts
  dsimp only
  rw [pair.2.2.2]
  exact (Classified.replay_once hashes d key ts).2

end Cylor.Crypto.V3.Actions.Ordered
