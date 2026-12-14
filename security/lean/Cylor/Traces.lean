/-
All finite traces of the executable allocator, including refused commands,
stale owners, crashes and recovery. The log is an observation, never part
of the authority's stored state.
-/
import Cylor.Authority

namespace Cylor.Allocator

def record : Report → List Call → List Call
  | .invoked q, calls => q :: calls
  | _, calls => calls

def run (ds : List Nat) (s : State) : List Event → State × List Call
  | [] => (s, [])
  | e :: es =>
    let u := step ds s e
    let v := run ds u.1 es
    (v.1, record u.2 v.2)

theorem run_advances {ds s} (h : Valid ds s.phase) (es) :
    Advances ds s (run ds s es).1 := by
  induction es generalizing s with
  | nil => exact ⟨h, fun _ => Nat.le_refl _, Nat.le_refl _⟩
  | cons e es ih =>
    have a := step_advances h e
    have b := ih a.valid
    exact ⟨b.valid, fun k => Nat.le_trans (a.mono k) (b.mono k), Nat.le_trans a.epoch b.epoch⟩

theorem initial_valid {ds : List Nat} (nonempty : ds ≠ []) : Valid ds initial.phase := by
  cases ds <;> simp_all [initial, Valid, Bounded]

theorem counters_bounded {ds} (nonempty : ds ≠ []) (es) :
    Bounded ds (run ds initial es).1.phase.stored :=
  stored_bounded (run_advances (initial_valid nonempty) es).valid

/-- Every stale owner stays fenced across all subsequent transitions. -/
theorem stays_fenced {ds s e} (valid : Valid ds s.phase) (old : e.epoch < s.epoch) (es) :
    let t := (run ds s es).1
    step ds t e = (t, .refused) :=
  stale_refused (Nat.ne_of_lt (Nat.lt_of_lt_of_le old (run_advances valid es).epoch))

def Before (ds : List Nat) (q r : Call) : Prop :=
  index 1 ds q.address < index 1 ds r.address ∧
  (q.document.isSome → index 0 ds q.address < index 0 ds r.address)

structure Ordered (ds : List Nat) (s : State) (calls : List Call) : Prop where
  located : ∀ q ∈ calls, ∃ r, Located ds q.address r ∧ (q.document.isSome ↔ r = [])
  start : ∀ q ∈ calls, ∀ k, lower k ds s.phase ≤ index k ds q.address
  order : calls.Pairwise (Before ds)

theorem trace_order {ds s} (h : Valid ds s.phase) (es) :
    Ordered ds s (run ds s es).2 := by
  induction es generalizing s with
  | nil => exact ⟨by simp [run], by simp [run], by simp [run]⟩
  | cons e es ih =>
    have advance := step_advances h e
    have rest := ih advance.valid
    have later : Ordered ds s (run ds (step ds s e).1 es).2 :=
      ⟨rest.located, fun q mem k => Nat.le_trans (advance.mono k) (rest.start q mem k), rest.order⟩
    simp only [run]
    cases evt : (step ds s e).2 <;> try exact later
    rename_i q
    obtain ⟨p, req, bytes, prev, _, rfl, next⟩ := invocation_reserved evt
    have ok : Sound ds p := by rw [prev] at h; exact h
    refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, rest.order⟩⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact ⟨p.remaining, ok.located, by simp [Plan.call]⟩
      · exact rest.located _ inTail
    · intro a mem k
      rcases List.mem_cons.mp mem with rfl | inTail
      · rw [prev]; exact Nat.le_refl _
      · exact later.start _ inTail k
    · intro a mem
      have one := rest.start a mem 1
      have zero := rest.start a mem 0
      rw [next] at one zero
      by_cases bottom : p.remaining = [] <;>
        simp [Before, Plan.call, lower, bottom] at one zero ⊢ <;> omega

theorem no_repeat {ds s} (h : Valid ds s.phase) (es) :
    ((run ds s es).2.map Call.address).Nodup := by
  apply List.pairwise_map.mpr
  apply (trace_order h es).order.imp
  intro a b ab eq
  exact Nat.ne_of_lt ab.1 (congrArg (index 1 ds) eq)

/-- The slot path selects its own keys. Block and leaf identify the
physical key inside that slot, including when the leaf index wraps. -/
def physical (leaves : Nat) (a : List Nat) :=
  (a.dropLast, a.getLastD 0 / leaves, a.getLastD 0 % leaves)

private theorem rebuild {a : List Nat} (h : a ≠ []) :
    a.dropLast ++ [a.getLastD 0] = a := by
  have eq : a.getLastD 0 = a.getLast h := by
    cases a with
    | nil => contradiction
    | cons i is => cases is <;> simp [List.getLastD]
  rw [eq]
  exact List.dropLast_concat_getLast h

theorem physical_once {ds s} (h : Valid ds s.phase) (es leaves) :
    ((run ds s es).2.map (fun q => physical leaves q.address)).Nodup := by
  have log := trace_order h es
  apply List.pairwise_map.mpr
  apply log.order.imp_of_mem
  intro a b ha hb ab same
  obtain ⟨_, la, _⟩ := log.located a ha
  obtain ⟨_, lb, _⟩ := log.located b hb
  simp only [physical, Prod.mk.injEq] at same
  have last := leaf_inj same.2.1 same.2.2
  have eq : a.address = b.address := by
    calc
      _ = _ := (rebuild la.nonempty).symm
      _ = _ := by rw [same.1, last]
      _ = _ := rebuild lb.nonempty
  exact Nat.ne_of_lt ab.1 (congrArg (index 1 ds) eq)

def bottomOrdinals (ds : List Nat) (calls : List Call) :=
  (calls.filter fun q => q.document.isSome).map fun q => index 0 ds q.address

theorem bottom_increasing {ds s} (h : Valid ds s.phase) (es) :
    (bottomOrdinals ds (run ds s es).2).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  apply ((trace_order h es).order.filter (fun q => q.document.isSome)).imp_of_mem
  exact fun ha _ ab => ab.2 (List.mem_filter.mp ha).2

/-- A crash before signing or after signing but before publication loses
the entire subtree. For a bottom position take suffix = []. This covers
every future recovery, including subsequent changes of owner. -/
theorem lost_reservation {ds s p} (valid : Valid ds s.phase)
    (pending : (∃ r, s.phase = .reserved p r) ∨ (∃ bytes, s.phase = .signed p bytes))
    (es) (q) (mem : q ∈ (run ds s (⟨s.epoch, .interrupt⟩ :: es)).2)
    (suffix : List Nat) : q.address ≠ p.address ++ suffix := by
  have hs : Sound ds p ∧ s.phase.stored = p.burn := by
    rcases pending with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at valid ⊢ <;> exact ⟨valid, rfl⟩
  let after : State := ⟨s.epoch+1, .stopped p.burn⟩
  have h : Valid ds after.phase := hs.1.burned
  have log := trace_order h es
  have inside : q ∈ (run ds after es).2 := by
    simpa [run, step, record, hs.2, after] using mem
  obtain ⟨_, loc, _⟩ := log.located q inside
  have lo : cut 1 ds p.burn ≤ index 1 ds q.address := log.start q inside 1
  intro eq
  rw [eq, hs.1.skip] at lo
  rw [eq] at loc
  exact Nat.not_lt_of_le lo (hs.1.located.subtree loc)

/-- An idle authority with no position left cannot be revived by any
suffix of the trace. Recovery can still return cached bytes. -/
theorem terminal {ds n c} (valid : Bounded ds c) (done : plan ds c = none)
    (es : List Event) :
    let result := run ds ⟨n, .idle c⟩ es
    result.2 = [] ∧ plan ds result.1.phase.stored = none := by
  let s : State := ⟨n, .idle c⟩
  have h : Valid ds s.phase := valid
  have full : lower 1 ds s.phase = total 1 ds := (exhausted_iff valid).mp done
  have advances := run_advances h es
  have stored := stored_bounded advances.valid
  constructor
  · have log := trace_order h es
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q mem
    obtain ⟨r, loc, _⟩ := log.located q mem
    have start := log.start q mem 1
    have bound := loc.interval 1
    have pos := span_one_pos r
    omega
  · apply (exhausted_iff stored).mpr
    exact Nat.le_antisymm (cut_le stored 1)
      (full ▸ Nat.le_trans (advances.mono 1) (lower_le_stored advances.valid 1))

theorem exhausted_reply {ds n c} (done : plan ds c = none) (r) :
    step ds ⟨n, .idle c⟩ ⟨n, .reserve r⟩ = (⟨n, .idle c⟩, .exhausted) := by
  simp [step, done]

theorem profile_once (d w : Fin 16) (es) :
    ((run (profile d w) initial es).2.map
      (fun q => physical (2 ^ height (width w.val)) q.address)).Nodup :=
  physical_once (initial_valid (by simp [profile, List.replicate_succ])) es _

theorem profile_ordinals (d w : Fin 16) (es) :
    let ds := profile d w
    let os := bottomOrdinals ds (run ds initial es).2
    os.Pairwise (· < ·) ∧ ∀ i ∈ os, i < width w.val ^ (d.val + 1) := by
  have h : Valid (profile d w) initial.phase :=
    initial_valid (by simp [profile, List.replicate_succ])
  refine ⟨bottom_increasing h es, ?_⟩
  intro i mem
  obtain ⟨q, entry, rfl⟩ := List.mem_map.mp mem
  obtain ⟨inLog, bottom⟩ := List.mem_filter.mp entry
  obtain ⟨r, loc, kind⟩ := (trace_order h es).located q inLog
  have bound := loc.interval 0
  rw [kind.mp bottom, span, capacity] at bound
  exact bound

/-- Even a later reservation that never reaches XMSS must be outside the
lost subtree. The skipped address itself is the case suffix = []. -/
theorem no_rereservation {ds s p} (valid : Valid ds s.phase)
    (pending : (∃ r, s.phase = .reserved p r) ∨ (∃ bytes, s.phase = .signed p bytes))
    (es : List Event) {n c q}
    (ready : (run ds s (⟨s.epoch, .interrupt⟩ :: es)).1 = ⟨n, .idle c⟩)
    (allocated : plan ds c = some q) (suffix : List Nat) :
    q.address ≠ p.address ++ suffix := by
  have hs : Sound ds p ∧ s.phase.stored = p.burn := by
    rcases pending with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at valid ⊢ <;> exact ⟨valid, rfl⟩
  let after : State := ⟨s.epoch+1, .stopped p.burn⟩
  have h : Valid ds after.phase := hs.1.burned
  have restart : (run ds after es).1 = ⟨n, .idle c⟩ := by
    simpa [run, step, hs.2, after] using ready
  have progress := run_advances h es
  rw [restart] at progress
  have ok := plan_correct (ds := ds) (c := c) progress.valid
  rw [allocated] at ok
  have lo : cut 1 ds p.burn ≤ cut 1 ds c := progress.mono 1
  have loc := ok.1.located
  intro eq
  rw [← ok.2, eq, hs.1.skip] at lo
  rw [eq] at loc
  exact Nat.not_lt_of_le lo (hs.1.located.subtree loc)

/-- A refused command can leave an existing reservation intact. The only
way to obtain a new reservation is to commit the planner's choice. -/
private theorem entered {ds s e p r} (h : (step ds s e).1.phase = .reserved p r) :
    s.phase = .reserved p r ∨
      ∃ c, s.phase = .idle c ∧ e = ⟨s.epoch, .reserve r⟩ ∧ plan ds c = some p := by
  unfold step at h
  split at h
  · exact .inl h
  · rename_i owner
    split at h <;> try contradiction
    · rename_i req c cmd ph
      split at h
      · exact .inl h
      · rename_i choice
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨c, ph, by cases e; simp_all, choice⟩
    · split at h <;> contradiction
    · exact .inl h
    · exact .inl h

private theorem origin_of_reservation {ds s es p r}
    (held : (run ds s es).1.phase = .reserved p r) :
    s.phase = .reserved p r ∨
    ∃ pre post n c, es = pre ++ ⟨n, .reserve r⟩ :: post ∧
      (run ds s pre).1 = ⟨n, .idle c⟩ ∧ plan ds c = some p := by
  induction es generalizing s with
  | nil => exact .inl held
  | cons e es ih =>
    rcases ih (s := (step ds s e).1) held with prior | ⟨pre, post, n, c, eq, atC, planned⟩
    · rcases entered prior with same | ⟨c, idle, evt, planned⟩
      · exact .inl same
      · exact .inr ⟨[], es, s.epoch, c, by simp [evt], by simp [run, ← idle], planned⟩
    · exact .inr ⟨e :: pre, post, n, c, by simp [eq], atC, planned⟩

/-- For any invocation after an arbitrary prefix from key generation,
exhibit the actual earlier reservation event and its durable write. -/
theorem prior_commit {ds es e q}
    (invoked : (step ds (run ds initial es).1 e).2 = .invoked q) :
    ∃ pre post n c p r, es = pre ++ ⟨n, .reserve r⟩ :: post ∧
      (run ds initial pre).1 = ⟨n, .idle c⟩ ∧ plan ds c = some p ∧
      (step ds ⟨n, .idle c⟩ ⟨n, .reserve r⟩).1.phase.stored = p.burn ∧
      (run ds initial es).1.phase.stored = p.burn ∧ q = p.call r := by
  obtain ⟨p, r, _, held, durable, job, _⟩ := invocation_reserved invoked
  rcases origin_of_reservation held with impossible | ⟨pre, post, n, c, eq, atC, planned⟩
  · contradiction
  exact ⟨pre, post, n, c, p, r, eq, atC, planned, (reserve_commits n r planned).2, durable, job⟩

end Cylor.Allocator
