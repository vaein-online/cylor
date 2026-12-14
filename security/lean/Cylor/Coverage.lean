/-
The trace contains exactly the accepted, individually verified records,
newest first. Neither the trace nor a list of missing indices is needed
by the compact reader.
-/
import Cylor.ReaderRules

namespace Cylor.Reader

inductive Represents (cfg : Config) : Checkpoint → List Entry → Prop where
  | empty : Represents cfg initial []
  | push {c xs kind e} (prior : Represents cfg c xs)
      (checked : Checked cfg e) (next : Follows cfg c kind e) :
      Represents cfg (advance cfg c kind e) (e :: xs)

def traceStep (xs : List Entry) : Decision → List Entry
  | .accept _ e => e :: xs
  | _ => xs

theorem step_represents {cfg c xs} (h : Represents cfg c xs) (r opts) :
    let result := receive cfg c r opts
    Represents cfg result.1 (traceStep xs result.2) := by
  simp only [receive]
  cases eq : assess cfg c r opts with
  | accept kind e =>
    obtain ⟨_, checked, next, _⟩ := accepted eq
    exact .push h checked next
  | _ => exact h

abbrev Input := Record × Options

def run (cfg : Config) (c : Checkpoint) (inputs : List Input) :=
  inputs.foldl (fun state x => (receive cfg state x.1 x.2).1) c

/-- Proof only. Replay the actual decisions, including all refusals. -/
def trace (cfg : Config) (c : Checkpoint) (xs : List Entry) : List Input → List Entry
  | [] => xs
  | (r, opts) :: tail =>
    let (next, out) := receive cfg c r opts
    trace cfg next (traceStep xs out) tail

theorem run_represents {cfg c xs} (h : Represents cfg c xs) (inputs) :
    Represents cfg (run cfg c inputs) (trace cfg c xs inputs) := by
  induction inputs generalizing c xs with
  | nil => exact h
  | cons x _ ih => exact ih (step_represents h x.1 x.2)

theorem reachable (cfg inputs) :
    Represents cfg (run cfg initial inputs) (trace cfg initial [] inputs) :=
  run_represents .empty inputs

theorem advance_head (cfg c kind e) :
    head cfg (advance cfg c kind e) = e.endpoint.after := by cases kind <;> rfl

theorem Represents.checked {cfg c xs} (h : Represents cfg c xs) :
    ∀ e ∈ xs, Checked cfg e := by
  induction h with
  | empty => simp
  | push _ ok _ ih => exact List.forall_mem_cons.mpr ⟨ok, ih⟩

theorem Represents.retention {cfg c xs} (h : Represents cfg c xs) :
    c.kept = if cfg.scope.archive then xs else xs.take 1 := by
  induction h with
  | empty => simp [initial]
  | @push c xs kind e _ _ _ ih =>
    cases mode : cfg.scope.archive <;> cases kind <;> simp_all [advance]

private theorem restore_records {cfg : Config} {xs : List Entry} (ok : ∀ e ∈ xs, Checked cfg e) :
    (xs.map Entry.record).mapM (fun r => (inspect cfg r).toOption) = some xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp ok
    unfold Checked at first
    simp only [List.map_cons, List.mapM_cons, first, ih rest]
    rfl

theorem reopen_exact {cfg c xs} (h : Represents cfg c xs) :
    reopen cfg (save cfg c) = some c := by
  have ok : ∀ e ∈ c.kept, Checked cfg e := by
    rw [h.retention]
    split
    · exact h.checked
    · exact fun e mem => h.checked e (List.mem_of_mem_take mem)
  simp [save, reopen, guard, restore_records ok]

theorem wrong_scope {cfg : Config} {s : Stored} (different : s.scope ≠ cfg.scope) :
    reopen cfg s = none := by simp [reopen, guard, different]

/-- The range bounds are needed to show coverage even after appending
a second gap and to rule out gaps on a complete checkpoint. -/
structure Bounded (cfg : Config) (c : Checkpoint) : Prop where
  origin : ∀ k, c.adoptedAt = some k → k < (head cfg c).count
  gaps : ∀ g ∈ c.skipped, g.1 < g.2 ∧ g.2 < (head cfg c).count

theorem Represents.bounded {cfg c xs} (h : Represents cfg c xs) : Bounded cfg c := by
  induction h with
  | empty => constructor <;> simp [initial]
  | @push c xs kind e _ _ next ih =>
    have le := next.index
    constructor
    · intro k origin
      rw [advance_head, Endpoint.after]
      cases kind with
      | adopted => cases origin; exact Nat.lt_succ_self _
      | _ => exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (ih.origin k origin)) le)
    · intro g mem
      rw [advance_head, Endpoint.after]
      have prior (old : g ∈ c.skipped) : g.1 < g.2 ∧ g.2 < e.endpoint.k + 1 :=
        ⟨(ih.gaps g old).1, by have := (ih.gaps g old).2; omega⟩
      cases kind with
      | bridged =>
        rcases List.mem_append.mp mem with old | new
        · exact prior old
        · obtain rfl := List.mem_singleton.mp new
          exact ⟨next.1, Nat.lt_succ_self _⟩
      | _ => exact prior mem

def Covered (cfg : Config) (c : Checkpoint) (i : Nat) : Prop :=
  i < (head cfg c).count ∧ (∀ k, c.adoptedAt = some k → k ≤ i) ∧
    ∀ g ∈ c.skipped, i < g.1 ∨ g.2 ≤ i

private theorem advance_covered {cfg c kind e} (h : Bounded cfg c) (next : Follows cfg c kind e)
    (i : Nat) :
    Covered cfg (advance cfg c kind e) i ↔ i = e.endpoint.k ∨ Covered cfg c i := by
  have le := next.index
  have later (ge : (head cfg c).count ≤ i) :
      (∀ k, c.adoptedAt = some k → k ≤ i) ∧ (∀ g ∈ c.skipped, i < g.1 ∨ g.2 ≤ i) :=
    ⟨fun k eq => Nat.le_trans (Nat.le_of_lt (h.origin k eq)) ge,
     fun g mem => .inr (Nat.le_trans (Nat.le_of_lt (h.gaps g mem).2) ge)⟩
  unfold Covered
  rw [advance_head, Endpoint.after]
  rcases Nat.lt_trichotomy i e.endpoint.k with lt | eq | gt
  · rw [or_iff_right (Nat.ne_of_lt lt)]
    cases kind with
    | linked => simp [advance, ← next.1, lt, Nat.lt_succ_of_lt lt]
    | adopted => simp [advance, next.1, Nat.not_le.mpr lt]
    | bridged =>
      simp only [advance, List.forall_mem_append, List.forall_mem_singleton,
        Nat.lt_succ_of_lt lt, Nat.not_le.mpr lt, or_false, true_and, and_assoc, and_left_comm,
        and_comm]
  · subst i
    have ⟨origin, gaps⟩ := later le
    simp only [true_or, iff_true, Nat.lt_succ_self, true_and]
    cases kind with
    | linked => exact ⟨origin, gaps⟩
    | adopted => exact ⟨by simp [advance], gaps⟩
    | bridged =>
      refine ⟨origin, ?_⟩
      simp only [advance, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨gaps, Or.inr (Nat.le_refl _)⟩
  · have large := Nat.not_lt.mpr (Nat.le_trans le (Nat.le_of_lt gt))
    simp [Nat.not_lt.mpr gt, Nat.ne_of_gt gt, large]

theorem Represents.coverage {cfg c xs} (h : Represents cfg c xs) (i : Nat) :
    Covered cfg c i ↔ ∃ e ∈ xs, e.endpoint.k = i := by
  induction h with
  | empty => simp [Covered, head, initial]
  | push prior _ next ih =>
    rw [advance_covered prior.bounded next, ih]
    simp [or_and_right, exists_or, eq_comm]

private theorem clean {cfg c} (h : Bounded cfg c) (full : complete cfg c) :
    c.adoptedAt = none ∧ c.skipped = [] := by
  simp only [complete, beq_iff_eq, verifiedPrefix] at full
  cases origin : c.adoptedAt with
  | some k =>
    have := h.origin _ origin
    simp [origin] at full
    omega
  | none =>
    refine ⟨rfl, ?_⟩
    cases gaps : c.skipped with
    | nil => rfl
    | cons g gs =>
      obtain ⟨lo, hi⟩ := h.gaps g (by simp [gaps])
      simp [origin, gaps] at full
      omega

theorem prefix_bound {cfg c} (h : Bounded cfg c) :
    verifiedPrefix cfg c ≤ (head cfg c).count := by
  unfold verifiedPrefix
  split
  · exact Nat.zero_le _
  cases gaps : c.skipped with
  | nil => exact Nat.le_refl _
  | cons g gs =>
    obtain ⟨lo, hi⟩ := h.gaps g (by simp [gaps])
    exact Nat.le_of_lt (Nat.lt_trans lo hi)

theorem advance_prefix {cfg c kind e} (h : Bounded cfg c) (next : Follows cfg c kind e) :
    verifiedPrefix cfg (advance cfg c kind e) =
      if kind = .linked ∧ complete cfg c then e.endpoint.k + 1 else verifiedPrefix cfg c := by
  cases kind with
  | linked =>
    by_cases full : complete cfg c
    · obtain ⟨origin, gaps⟩ := clean h full
      rw [if_pos ⟨rfl, full⟩]
      simp only [verifiedPrefix, advance_head, Endpoint.after]
      simp [advance, origin, gaps]
    · rw [if_neg (fun h => full h.2)]
      cases origin : c.adoptedAt with
      | some => simp [verifiedPrefix, advance, origin]
      | none =>
        cases gaps : c.skipped with
        | nil => simp [complete, verifiedPrefix, origin, gaps] at full
        | cons => simp [verifiedPrefix, advance, origin, gaps]
  | adopted =>
    have bound := prefix_bound h
    rw [next.1] at bound
    rw [Nat.eq_zero_of_le_zero bound]
    simp [verifiedPrefix, advance]
  | bridged =>
    cases gaps : c.skipped <;> simp [verifiedPrefix, advance, gaps]

theorem advance_complete {cfg c kind e} (h : Bounded cfg c) (next : Follows cfg c kind e) :
    complete cfg (advance cfg c kind e) ↔ kind = .linked ∧ complete cfg c := by
  have lt := Nat.lt_succ_of_le (Nat.le_trans (prefix_bound h) next.index)
  rw [complete, beq_iff_eq, advance_head, advance_prefix h next]
  simp [Endpoint.after, Nat.ne_of_lt lt]

theorem require_full {cfg c xs r opts kind e} (h : Represents cfg c xs)
    (full : opts.requireFull = true) (ok : assess cfg c r opts = .accept kind e) :
    complete cfg (receive cfg c r opts).1 := by
  obtain ⟨_, _, next, guard, _⟩ := accepted ok
  simp only [receive, ok, update]
  exact (advance_complete h.bounded next).mpr (guard full)

/-- The reported prefix ends at exactly the first unchecked index.
If the prefix is complete, this is the next index beyond the head. -/
theorem Represents.prefix_exact {cfg c xs} (h : Represents cfg c xs) :
    (∀ i < verifiedPrefix cfg c, Covered cfg c i) ∧ ¬Covered cfg c (verifiedPrefix cfg c) := by
  induction h with
  | empty => simp [verifiedPrefix, Covered, head, initial]
  | @push c xs kind e prior _ next ih =>
    rw [advance_prefix prior.bounded next]
    split
    · rename_i full
      obtain ⟨rfl, full⟩ := full
      have eq : verifiedPrefix cfg c = e.endpoint.k := (beq_iff_eq.mp full).trans next.1.symm
      constructor
      · intro i lt
        rw [advance_covered prior.bounded next]
        exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt)).imp_right fun small =>
          ih.1 i (eq.symm ▸ small)
      · intro covered
        have larger := covered.1
        rw [advance_head] at larger
        exact Nat.lt_irrefl _ larger
    · rename_i notFull
      have lt : verifiedPrefix cfg c < e.endpoint.k := by
        have bound := prefix_bound prior.bounded
        cases kind with
        | linked =>
          have ne : verifiedPrefix cfg c ≠ (head cfg c).count :=
            fun eq => notFull ⟨rfl, beq_iff_eq.mpr eq⟩
          rw [next.1]
          omega
        | adopted => rw [next.1] at bound; exact Nat.lt_of_le_of_lt bound next.2
        | bridged => exact Nat.lt_of_le_of_lt bound next.1
      constructor
      · intro i small
        exact (advance_covered prior.bounded next _).mpr (.inr (ih.1 i small))
      · rw [advance_covered prior.bounded next, or_iff_right (Nat.ne_of_lt lt)]
        exact ih.2

/-- A complete history checks the signature of each exact record under
the pinned verifier, extending both the commitment and physical order. -/
inductive SignedPrefix (cfg : Config) : List Entry → Head → Prop where
  | genesis : SignedPrefix cfg [] ⟨0, cfg.genesis, 0⟩
  | link {xs h e} (prior : SignedPrefix cfg xs h) (ok : Checked cfg e)
      (index : e.endpoint.k = h.count) (before : e.endpoint.before = h.commitment)
      (order : h.nextOrdinal ≤ e.endpoint.ordinal) :
      SignedPrefix cfg (e :: xs) e.endpoint.after

theorem SignedPrefix.indices {cfg xs h} (signed : SignedPrefix cfg xs h) :
    xs.reverse.map (fun e => e.endpoint.k) = List.range h.count := by
  induction signed with
  | genesis => rfl
  | link _ _ index _ _ ih =>
    simp [Endpoint.after, List.range_succ, index, ih, ← List.map_reverse]

theorem Represents.signed {cfg c xs} (h : Represents cfg c xs) (full : complete cfg c) :
    SignedPrefix cfg xs (head cfg c) := by
  induction h with
  | empty => exact .genesis
  | push prior ok next ih =>
    obtain ⟨rfl, before⟩ := (advance_complete prior.bounded next).mp full
    rw [advance_head]
    exact .link (ih before) ok next.1 next.2.1 next.2.2

theorem Represents.complete_iff {cfg c xs} (h : Represents cfg c xs) :
    complete cfg c ↔ xs.reverse.map (fun e => e.endpoint.k) = List.range (head cfg c).count := by
  refine ⟨fun full => (h.signed full).indices, fun all => ?_⟩
  rw [complete, beq_iff_eq]
  refine Nat.le_antisymm (prefix_bound h.bounded) (Nat.le_of_not_lt ?_)
  intro lt
  have mem := List.mem_range.mpr lt
  rw [← all, List.mem_map] at mem
  obtain ⟨e, inTrace, eq⟩ := mem
  exact h.prefix_exact.2 ((h.coverage _).mpr ⟨e, List.mem_reverse.mp inTrace, eq⟩)

/-- Even an authentic late arrival cannot fill a hole in this reader.
The statement holds through arbitrary continuations. -/
theorem permanent {cfg c xs i} (h : Represents cfg c xs) (passed : i < (head cfg c).count)
    (inputs : List Input) :
    i < (head cfg (run cfg c inputs)).count ∧
    (Covered cfg (run cfg c inputs) i ↔ Covered cfg c i) := by
  induction inputs generalizing c xs with
  | nil => exact ⟨passed, Iff.rfl⟩
  | cons x tail ih =>
    have ok := step_represents h x.1 x.2
    have one : i < (head cfg (receive cfg c x.1 x.2).1).count ∧
        (Covered cfg (receive cfg c x.1 x.2).1 i ↔ Covered cfg c i) := by
      simp only [receive]
      cases eq : assess cfg c x.1 x.2 with
      | accept kind e =>
        have next := (accepted eq).2.2.1
        have lt := Nat.lt_of_lt_of_le passed next.index
        rw [update, advance_head, advance_covered h.bounded next, or_iff_right (Nat.ne_of_lt lt)]
        exact ⟨Nat.lt_succ_of_lt lt, Iff.rfl⟩
      | _ => exact ⟨passed, Iff.rfl⟩
    have rest := ih ok one.1
    exact ⟨rest.1, rest.2.trans one.2⟩

theorem incomplete_stays {cfg c xs} (h : Represents cfg c xs) (gap : complete cfg c = false)
    (inputs) : complete cfg (run cfg c inputs) = false := by
  have ne : verifiedPrefix cfg c ≠ (head cfg c).count := by simpa [complete] using gap
  have lt := Nat.lt_of_le_of_ne (prefix_bound h.bounded) ne
  obtain ⟨passed, same⟩ := permanent h lt inputs
  apply Bool.eq_false_iff.mpr
  intro full
  rw [complete, beq_iff_eq] at full
  exact h.prefix_exact.2 (same.mp ((run_represents h inputs).prefix_exact.1 _ (full ▸ passed)))

/-- A lookup in compact mode has only the newest signed record to
compare. Archive mode can also resolve older checked indices, never the
missing entries of a bridge. Compare heads, even for different packages. -/
theorem past_verdict {cfg c xs r opts e} (h : Represents cfg c xs)
    (ok : inspect cfg r = .ok e) (ordinary : opts.adopt = false)
    (passed : e.endpoint.k < (head cfg c).count) :
    let known := if cfg.scope.archive then xs else xs.take 1
    receive cfg c r opts = (c,
      match known.find? (fun a => a.endpoint.k == e.endpoint.k) with
      | none => .reject .old
      | some prior =>
        if prior.endpoint.after = e.endpoint.after then .reject .stale
        else .conflict ⟨prior.record, e.record, none⟩) := by
  rw [past ok ordinary passed]
  simp only [compareOld, retained, h.retention]
  rfl

theorem archive_lookup {cfg c xs} (h : Represents cfg c xs) (archive : cfg.scope.archive)
    (i : Nat) : (retained c i).isSome ↔ Covered cfg c i := by
  simp [retained, h.retention, archive, List.find?_isSome, h.coverage]

/-- The durable image omits locally derived endpoints. It represents a
trace if it is the projection of a checkpoint for that trace. -/
def Stored.represents (s : Stored) (cfg : Config) (xs : List Entry) : Prop :=
  ∃ c, Represents cfg c xs ∧ save cfg c = s

theorem Stored.resume {cfg s xs} (saved : Stored.represents s cfg xs) :
    ∃ c, reopen cfg s = some c ∧ Represents cfg c xs ∧
      ∀ inputs, (save cfg (run cfg c inputs)).represents cfg (trace cfg c xs inputs) := by
  obtain ⟨c, h, rfl⟩ := saved
  exact ⟨c, reopen_exact h, h, fun inputs => ⟨_, run_represents h inputs, rfl⟩⟩

/-- At position i in chronological order, the local verifier succeeded
on the actual document and package at logical index i. -/
theorem signature_at {cfg c xs} (h : Represents cfg c xs) (full : complete cfg c)
    {i} (lt : i < (head cfg c).count) :
    ∃ e, xs.reverse[i]? = some e ∧ e.endpoint.k = i ∧ cfg.verify e.record = some e.endpoint := by
  have pos := List.getElem?_range lt
  rw [← h.complete_iff.mp full, List.getElem?_map] at pos
  cases found : xs.reverse[i]? with
  | none => rw [found] at pos; contradiction
  | some e =>
    rw [found] at pos
    have checked := h.checked e (List.mem_reverse.mp (List.mem_of_getElem? found))
    exact ⟨e, rfl, Option.some.inj pos, (inspect_ok checked).2.1⟩

end Cylor.Reader
