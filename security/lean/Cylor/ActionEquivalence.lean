/-
The list rule specifies the behavior of the indexed application.
Compare membership for every byte string, never the order of the buckets.
-/
import Cylor.Actions

namespace Cylor.Crypto.V3.Actions

/-- The reference keeps identifiers in reverse order of first use. -/
structure ListSnapshot where
  domain : Domain
  transport : Compact.State
  consumed : List Bytes
  receipts : List Receipt

def ListSnapshot.init (d : Domain) (key : Bytes) : ListSnapshot :=
  ⟨d, .init key, [], []⟩

def ListSnapshot.consume (ids : List Bytes) (k : Bytes) : Bool × List Bytes :=
  if k ∈ ids then (true, ids) else (false, k :: ids)

variable (hashes : Hashes Id)

/-- A refusal has no replacement snapshot. Both kinds of acceptance
record the exact verdict and adopt the next transport state. -/
def ListSnapshot.step (l : ListSnapshot) (t : Transaction) : Option ListSnapshot :=
  let answer := Compact.step hashes l.transport l.domain.context t.action.message t.payload
  answer.1.map fun v =>
    let (used, ids) := consume l.consumed t.action.identifier
    ⟨l.domain, answer.2, ids, ⟨v, if used then none else some t.action⟩ :: l.receipts⟩

def ListSnapshot.replay (l : ListSnapshot) (ts : List Transaction) : ListSnapshot :=
  ts.foldl (fun prev t => (prev.step hashes t).getD prev) l

def Snapshot.Agrees (s : Snapshot) (l : ListSnapshot) : Prop :=
  s.state.domain = l.domain ∧ s.state.transport = l.transport ∧
    (∀ k, k ∈ s.state.consumed ↔ k ∈ l.consumed) ∧ s.receipts = l.receipts

/-- Both refuse or both commit the same verdict, effect and next state. -/
theorem step_equiv {s : Snapshot} {l : ListSnapshot} (same : s.Agrees l) (t : Transaction) :
    Option.Rel Snapshot.Agrees
      (Option.map (fun c => s.record (some c)) (step hashes s.state t)) (l.step hashes t) := by
  obtain ⟨dom, root, ids, receipts⟩ := same
  simp only [ListSnapshot.step, ← dom, ← root]
  cases valid : (Compact.step hashes s.state.transport s.state.domain.context
      t.action.message t.payload).1 with
  | none =>
    rw [step_refused hashes _ _ valid]
    exact .none
  | some v =>
    by_cases used : t.action.identifier ∈ s.state.consumed
    · rw [step_duplicate hashes _ _ valid used]
      simp only [ListSnapshot.consume, if_pos ((ids _).mp used)]
      exact .some ⟨rfl, rfl, ids, congrArg (List.cons _) receipts⟩
    · rw [step_fresh hashes _ _ valid used]
      simp only [ListSnapshot.consume, if_neg (mt (ids _).mpr used)]
      refine .some ⟨rfl, rfl, fun k => ?_, congrArg (List.cons _) receipts⟩
      change k ∈ s.state.consumed.insert t.action.identifier ↔ k ∈ t.action.identifier :: l.consumed
      rw [Std.HashSet.mem_insert, beq_iff_eq, ids k, List.mem_cons, eq_comm]

/-- Continue any matching checkpoints, even after discarding a branch.
No premise about receipt order relative to either set is needed. -/
theorem replay_equiv {s : Snapshot} {l : ListSnapshot} (same : s.Agrees l) (ts : List Transaction) :
    (replay hashes s ts).Agrees (l.replay hashes ts) := by
  induction ts generalizing s l with
  | nil => exact same
  | cons t ts ih =>
    apply ih
    rw [advance_eq]
    change (s.record (step hashes s.state t)).Agrees ((l.step hashes t).getD l)
    have h := step_equiv hashes same t
    cases hi : step hashes s.state t <;> cases hl : l.step hashes t <;>
      rw [hi, hl] at h <;> cases h
    · exact same
    · assumption

theorem replay_init_equiv (d : Domain) (key : Bytes) (ts : List Transaction) :
    (replay hashes (Snapshot.init d key) ts).Agrees ((ListSnapshot.init d key).replay hashes ts) :=
  replay_equiv hashes ⟨rfl, rfl, by simp [Snapshot.init, State.init, ListSnapshot.init], rfl⟩ ts

end Cylor.Crypto.V3.Actions
