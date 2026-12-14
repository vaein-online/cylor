/-
The only check on a command stream is that its requests can be framed.
Derive the position, kind and original request of every XMSS invocation
from the allocator, including invocations followed by an interruption.
-/
import Cylor.Traces
import Cylor.Profile

namespace Cylor.Signing

open Allocator Wire

def admissible (e : Event) : Bool :=
  match e.command with
  | .reserve r => decide (Fits r.context ∧ Fits r.message)
  | _ => true

structure Trace where
  events : List Event
  checked : events.all admissible

/-- Reject the whole stream on a length error. Never filter the call log. -/
def check (events : List Event) : Option Trace :=
  if h : events.all admissible then some ⟨events, h⟩ else none

theorem check_iff {es} : (check es).isSome ↔
    ∀ n r, (⟨n, .reserve r⟩ : Event) ∈ es → Fits r.context ∧ Fits r.message := by
  have ok : (check es).isSome ↔ es.all admissible := by
    unfold check
    split <;> simp_all
  rw [ok, List.all_eq_true]
  constructor
  · exact fun h n r mem => of_decide_eq_true (h _ mem)
  · rintro h ⟨n, cmd⟩ mem
    cases cmd <;> simp [admissible]
    exact h n _ mem

def calls (p : Profile) (t : Trace) :=
  (run (profile p.high p.low) initial t.events).2

private theorem valid (p : Profile) : Valid (profile p.high p.low) initial.phase :=
  initial_valid (by simp [profile, List.replicate_succ])

private theorem record_iff {q report tail} :
    q ∈ record report tail ↔ report = .invoked q ∨ q ∈ tail := by
  cases report <;> simp [record, eq_comm]

/-- No finish or delivery is required, whatever follows the invocation. -/
theorem invocation_iff {ds s es q} :
    q ∈ (run ds s es).2 ↔
    ∃ pre e post, es = pre ++ e :: post ∧ (step ds (run ds s pre).1 e).2 = .invoked q := by
  constructor
  · induction es generalizing s with
    | nil => simp [run]
    | cons event es ih =>
      intro mem
      simp only [run, record_iff] at mem
      rcases mem with now | later
      · exact ⟨[], event, es, rfl, now⟩
      · obtain ⟨pre, e, post, eq, invoked⟩ := ih later
        exact ⟨event :: pre, e, post, by simp [eq], invoked⟩
  · rintro ⟨pre, e, post, rfl, invoked⟩
    induction pre generalizing s with
    | nil => exact record_iff.mpr (.inl invoked)
    | cons event pre ih => exact record_iff.mpr (.inr (ih (s := (step ds s event).1) invoked))

/-- The actual reserve command supplied the bottom request. The invocation
command carries only the opaque result of the primitive. -/
theorem reserved_request {p t a r} (mem : ⟨a, some r⟩ ∈ calls p t) :
    (∃ n, (⟨n, .reserve r⟩ : Event) ∈ t.events) ∧ Fits r.context ∧ Fits r.message := by
  obtain ⟨_, _, _, eq, invoked⟩ := invocation_iff.mp mem
  obtain ⟨_, _, n, _, plan, req, earlier, _, _, _, _, job⟩ := prior_commit invoked
  have same : r = req := by
    have doc := congrArg Call.document job
    by_cases last : plan.remaining = [] <;> simp [Plan.call, last] at doc
    exact doc
  subst req
  have held : (⟨n, .reserve r⟩ : Event) ∈ t.events := by rw [eq, earlier]; simp
  exact ⟨⟨n, held⟩, of_decide_eq_true (List.all_eq_true.mp t.checked _ held)⟩

theorem dimensions {ds a rest b} (loc : Located ds a rest)
    (uniform : ∀ x ∈ ds, x = b) :
    a.length + rest.length = ds.length ∧ ∀ i ∈ a, i < b := by
  induction loc with
  | here hi =>
    simp at uniform
    rw [uniform.1] at hi
    simp [hi, Nat.add_comm]
  | down hi _ ih =>
    simp at uniform
    obtain ⟨len, bounds⟩ := ih uniform.2
    rw [uniform.1] at hi
    simpa [hi, Nat.succ_add, len] using bounds

def leaves (p : Profile) := 2 ^ height p.width

structure Position (p : Profile) (P : List Nat) (i : Nat) (doc : Option Request) : Prop where
  depth : P.length + 1 ≤ p.depth
  bottom : doc.isSome ↔ P.length + 1 = p.depth
  path : ∀ j ∈ P, j < p.width
  digit : i < p.width
  block : i / leaves p < keys p.width
  leaf : i % leaves p < leaves p

theorem position {p t P i doc} (mem : ⟨P ++ [i], doc⟩ ∈ calls p t) :
    Position p P i doc := by
  obtain ⟨rest, loc, kind⟩ := (trace_order (valid p) t.events).located _ mem
  obtain ⟨len, bounds⟩ := dimensions (b := p.width) loc
    (fun _ hx => (List.mem_replicate.mp hx).2)
  change (P ++ [i]).length + rest.length = (List.replicate p.depth p.width).length at len
  simp only [List.length_append, List.length_singleton, List.length_replicate] at len
  have hi : i < p.width := bounds i (by simp)
  refine ⟨by omega, kind.trans ?_, fun j hj => bounds j (by simp [hj]), hi,
    key_in_range p.low.isLt hi, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  rw [← List.length_eq_zero]
  omega

theorem split_call {p t q} (mem : q ∈ calls p t) :
    ∃ P i, q.address = P ++ [i] := by
  obtain ⟨_, loc, _⟩ := (trace_order (valid p) t.events).located _ mem
  rcases List.eq_nil_or_concat q.address with empty | ⟨P, i, eq⟩
  · exact absurd empty loc.nonempty
  · exact ⟨P, i, by simpa using eq⟩

theorem addresses_once (p t) : ((calls p t).map Call.address).Nodup :=
  no_repeat (valid p) t.events

end Cylor.Signing
