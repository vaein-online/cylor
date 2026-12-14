import Cylor.Reader

namespace Cylor.Reader

theorem inspect_ok {cfg r e} (h : inspect cfg r = .ok e) :
    e.record = r ∧ cfg.verify r = some e.endpoint ∧
    (e.endpoint.k = 0 → e.endpoint.before = cfg.genesis) ∧ e.endpoint.k ≤ e.endpoint.ordinal := by
  unfold inspect at h
  split at h
  · contradiction
  · rename_i x ok
    split at h
    · contradiction
    · rename_i valid
      split at h
      · contradiction
      · cases h
        exact ⟨rfl, ok, fun z => Decidable.of_not_not fun ne => valid ⟨z, ne⟩, Nat.le_of_not_gt ‹_›⟩

/-- A successful check is tied to this exact package and document. -/
def Checked (cfg : Config) (e : Entry) := inspect cfg e.record = .ok e

/-- Only a direct link can extend the verified prefix. Both other
transitions have a strictly positive gap. -/
def Follows (cfg : Config) (c : Checkpoint) (kind : Advance) (e : Entry) : Prop :=
  let h := head cfg c
  let x := e.endpoint
  match kind with
  | .linked => x.k = h.count ∧ x.before = h.commitment ∧ h.nextOrdinal ≤ x.ordinal
  | .adopted => h.count = 0 ∧ 0 < x.k
  | .bridged => h.count < x.k ∧ h.nextOrdinal + (x.k - h.count) ≤ x.ordinal ∧
      ∃ bytes, cfg.checkBridge h x bytes = .verified

theorem Follows.index {cfg c kind e} (h : Follows cfg c kind e) :
    (head cfg c).count ≤ e.endpoint.k := by
  cases kind with
  | linked => exact Nat.le_of_eq h.1.symm
  | bridged => exact Nat.le_of_lt h.1
  | adopted => exact h.1.symm ▸ Nat.le_of_lt h.2

private theorem noConflict {c e b kind a}
    (h : contradiction c e b = .accept kind a) : False := by
  unfold contradiction at h
  split at h <;> contradiction

private theorem noOld {c e kind a}
    (h : compareOld c e = .accept kind a) : False := by
  unfold compareOld at h
  split at h
  · contradiction
  · split at h <;> contradiction

private theorem forward_ok {cfg c e b kind a}
    (le : (head cfg c).count ≤ e.endpoint.k)
    (h : forward cfg c e b = .accept kind a) : a = e ∧ Follows cfg c kind a ∧ kind ≠ .adopted := by
  simp only [forward] at h
  split at h
  · contradiction
  split at h
  · exact (noConflict h).elim
  rename_i room
  split at h
  · rename_i same
    split at h
    · exact (noConflict h).elim
    rename_i before
    split at h
    · cases h
      exact ⟨rfl, ⟨same, Decidable.of_not_not before, by omega⟩, by decide⟩
    · contradiction
  · rename_i later
    split at h
    · contradiction
    rename_i bytes _
    split at h
    · contradiction
    · contradiction
    · exact (noConflict h).elim
    · rename_i verified
      cases h
      exact ⟨rfl, ⟨by omega, Nat.le_of_not_gt room, bytes, verified⟩, by decide⟩

private theorem proposal_ok {cfg c e opts kind a}
    (h : propose cfg c e opts = .accept kind a) :
    a = e ∧ Follows cfg c kind a ∧ (kind = .adopted → opts.adopt ∧ opts.bridge = none) := by
  unfold propose at h
  split at h
  · split at h
    · rename_i fresh
      cases h
      exact ⟨rfl, ⟨fresh.1, fresh.2.1⟩, fun _ => ⟨by assumption, fresh.2.2⟩⟩
    · contradiction
  · split at h
    · exact (noOld h).elim
    · obtain ⟨same, ok, ne⟩ := forward_ok (Nat.le_of_not_gt ‹_›) h
      exact ⟨same, ok, fun eq => (ne eq).elim⟩

theorem accepted {cfg c r opts kind e}
    (h : assess cfg c r opts = .accept kind e) :
    inspect cfg r = .ok e ∧ Checked cfg e ∧ Follows cfg c kind e ∧
    (opts.requireFull → kind = .linked ∧ complete cfg c) ∧
    (kind = .adopted → opts.adopt ∧ opts.bridge = none) := by
  unfold assess at h
  split at h
  · contradiction
  rename_i a checked
  generalize proposed : propose cfg c a opts = result at h
  cases result with
  | accept k x =>
    simp only [requireFull] at h
    split at h
    · contradiction
    rename_i guard
    cases h
    obtain ⟨rfl, ok, adopt⟩ := proposal_ok proposed
    refine ⟨checked, ?_, ok, ?_, adopt⟩
    · unfold Checked
      rw [(inspect_ok checked).1]
      exact checked
    · simpa using guard
  | _ => contradiction

/-- Rejection includes every non-advancing result, even if the caller
appends a conflict to a separate log. -/
theorem rejected {cfg c r opts}
    (h : ∀ kind e, assess cfg c r opts ≠ .accept kind e) :
    (receive cfg c r opts).1 = c := by
  simp only [receive]
  cases eq : assess cfg c r opts with
  | accept k e => exact (h k e eq).elim
  | _ => rfl

theorem full_gate (cfg c kind e opts) (full : opts.requireFull = true) :
    requireFull cfg c opts (.accept kind e) =
      if kind = .linked ∧ complete cfg c then .accept kind e else .reject .incomplete := by
  cases kind <;> cases same : complete cfg c <;> simp [requireFull, full, same]

theorem adoption {cfg c r opts e} (ok : inspect cfg r = .ok e) (requested : opts.adopt = true) :
    assess cfg c r opts =
      if (head cfg c).count = 0 ∧ 0 < e.endpoint.k ∧ opts.bridge = none then
        if opts.requireFull then .reject .incomplete else .accept .adopted e
      else .reject .adoptionError := by
  simp only [assess, ok, propose, requested, if_true]
  split <;> simp [requireFull]

theorem adopted_only {cfg c r opts e} (h : assess cfg c r opts = .accept .adopted e) :
    opts.adopt ∧ opts.bridge = none ∧ (head cfg c).count = 0 ∧ 0 < e.endpoint.k := by
  obtain ⟨_, _, fresh, _, adopt⟩ := accepted h
  exact ⟨(adopt rfl).1, (adopt rfl).2, fresh⟩

theorem past {cfg c r opts e} (ok : inspect cfg r = .ok e) (ordinary : opts.adopt = false)
    (passed : e.endpoint.k < (head cfg c).count) :
    receive cfg c r opts = (c, compareOld c e) := by
  simp only [receive, assess, ok, propose, ordinary, Bool.false_eq_true, if_false, passed, if_true]
  unfold compareOld
  split
  · rfl
  · split <;> rfl

end Cylor.Reader
