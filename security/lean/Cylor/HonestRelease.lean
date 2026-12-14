/- Honest returns through the signer machine, including cached certificates
and a restart from the current durable branch of the same root. -/
import Cylor.HonestRecords

namespace Cylor.Crypto.V3.Instance

open Wire Allocator Signer

variable {p : Profile} (hashes : Hashes Id) (inst : Instance p) (root : Root)

/-- Each active edge retains the exact bytes of a child call at that
path, made using this root's keys. Counters are bounded separately. -/
def Active (P : List Nat) : Branch → Prop
  | .next _ => True
  | .active i cert child =>
    inst.Signed hashes root (P ++ [i]) none cert ∧ Active (P ++ [i]) child

/-- Planning may drop a spent suffix. Every certificate it reuses belongs
to the retained path. The burn can be loaded immediately, while installation
requires an honest return for the new edge. -/
structure Prepared (P : List Nat) (pl : Plan) : Prop where
  parents : inst.Parents hashes root P pl.address pl.parents
  burn : inst.Active hashes root P pl.burn
  install : ∀ record, inst.Signed hashes root (P ++ pl.address) none record →
    inst.Active hashes root P (pl.install record)

variable {hashes : Hashes Id} {inst : Instance p} {root : Root}

theorem active_plan {P ds c pl} (active : inst.Active hashes root P c)
    (chosen : plan ds c = some pl) : inst.Prepared hashes root P pl := by
  induction ds generalizing P c pl with
  | nil => simp [plan] at chosen
  | cons b bs ih =>
    have localPlan {i} (ok : here b bs i = some pl) : inst.Prepared hashes root P pl := by
      unfold here at ok
      split at ok <;> simp at ok
      subst pl
      exact ⟨.last, trivial, fun _ signed => ⟨signed, trivial⟩⟩
    cases c with
    | next => exact localPlan chosen
    | active i cert child =>
      simp only [Active] at active
      simp only [plan] at chosen
      cases h : plan bs child with
      | none =>
        rw [h] at chosen
        exact localPlan chosen
      | some sub =>
        rw [h] at chosen
        cases chosen
        have below := ih active.2 h
        refine ⟨.down active.1 below.parents, ⟨active.1, below.burn⟩, fun record made =>
          ⟨active.1, below.install record ?_⟩⟩
        simpa [descend] using made

variable (hashes : Hashes Id) (inst : Instance p) (root : Root)

/-- Keep the admitted request together with its reservation. While an
activation write is pending, both possible durable branches are honest. -/
def Consistent : Work → Phase → Prop
  | .idle, .idle c | .idle, .stopped c => inst.Active hashes root [] c
  | .reserving r, .idle c =>
    inst.Active hashes root [] c ∧ Fits r.context ∧ Fits r.message
  | .reserved r, .reserved pl req | .calling r, .reserved pl req =>
    inst.Prepared hashes root [] pl ∧ r = req ∧ Fits req.context ∧ Fits req.message
  | .activating r, .signed pl record =>
    inst.Prepared hashes root [] pl ∧ pl.remaining ≠ [] ∧
      inst.Signed hashes root pl.address none record ∧ Fits r.context ∧ Fits r.message
  | _, _ => False

/-- Only a return consumed by an outstanding call has to supply bytes.
A lost call, an interrupt, and either outcome of a write require none. -/
def HonestInput (M : Machine) (x : Input) : Prop :=
  match x, M.work, M.state.phase with
  | .returned record, .calling _, .reserved pl req =>
    inst.HonestReturn hashes root M.state.epoch pl req record
  | _, _, _ => True

variable {hashes : Hashes Id} {inst : Instance p} {root : Root}

private theorem activate {pl : Plan} {record : Bytes}
    (ready : inst.Prepared hashes root [] pl)
    (signed : inst.Signed hashes root pl.address none record) :
    inst.Active hashes root [] (pl.install record) :=
  ready.install record signed

private theorem child_return {n pl req record}
    (made : inst.HonestReturn hashes root n pl req record) (child : pl.remaining ≠ []) :
    inst.Signed hashes root pl.address none record :=
  ⟨n, pl, req, by simp [Plan.call, child], made⟩

theorem consistent_step {M : Machine} {x : Input}
    (ok : inst.Consistent hashes root M.work M.state.phase)
    (honest : inst.HonestInput hashes root M x) :
    let next := (Signer.step p M x).machine
    inst.Consistent hashes root next.work next.state.phase := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases work <;> cases phase <;> simp only [Consistent] at ok <;> try contradiction
  all_goals
    cases x <;> simp only [Signer.step, choose, allocate] <;>
      (repeat' split) <;>
      simp_all [Consistent, HonestInput, Allocator.run, Allocator.step, Phase.stored,
        Signing.admissible]

  all_goals first
    | exact ok.1.burn
    | exact activate ok.1 ok.2.1
    | exact child_return honest (by assumption)
    | exact active_plan ok.1 (by assumption)
    | exact (active_plan ok.1 (by assumption)).burn

variable (hashes : Hashes Id) (inst : Instance p) (root : Root)

/-- Generate once. The storage contract permits a new session to load the
current durable branch of this root, never a volatile continuation. -/
inductive FromRoot : Machine → Prop
  | start : FromRoot Signer.start
  | step {M x} : FromRoot M → inst.HonestInput hashes root M x →
      FromRoot (Signer.step p M x).machine
  | restart {M} (generation : Nat) : FromRoot M →
      FromRoot (resume generation M.state.phase.stored)

variable {hashes : Hashes Id} {inst : Instance p} {root : Root}

private theorem stored {work phase} (ok : inst.Consistent hashes root work phase) :
    inst.Active hashes root [] phase.stored := by
  cases work <;> cases phase <;> simp only [Consistent, Phase.stored] at ok ⊢ <;>
    first | contradiction | exact ok | exact ok.1 | exact ok.1.burn

theorem from_root_invariant {M : Machine} (run : inst.FromRoot hashes root M) :
    Valid (shape p) M.state.phase ∧ inst.Consistent hashes root M.work M.state.phase := by
  induction run with
  | start =>
    exact ⟨initial_valid (by simp [shape, profile, List.replicate_succ]), trivial⟩
  | step _ honest ih =>
    exact ⟨(run_advances ih.1 _).valid, consistent_step ih.2 honest⟩
  | restart _ _ ih => exact ⟨stored_bounded ih.1, stored ih.2⟩

theorem active_stored {M : Machine} (run : inst.FromRoot hashes root M) :
    inst.Active hashes root [] M.state.phase.stored :=
  stored (from_root_invariant run).2

/-- A successful release after any honest prefix, including restarts, verifies
under the original key, on the request in flight, at its reserved address.
The proof uses the host's return at this step and every earlier consumed
return. The machine alone treats those bytes as opaque. -/
theorem verify_release {M : Machine} {x : Input} {bytes : Bytes}
    (key : inst.root hashes = some root) (run : inst.FromRoot hashes root M)
    (honest : inst.HonestInput hashes root M x)
    (released : (Signer.step p M x).output = .signature bytes) :
    ∃ pl req, M.state.phase = .reserved pl req ∧ M.work = .calling req ∧
      pl.remaining = [] ∧ verify hashes root.bytes req.context req.message bytes =
        some pl.address := by
  obtain ⟨valid, ok⟩ := from_root_invariant run
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases work <;> cases phase <;> simp only [Consistent] at ok <;> try contradiction
  all_goals
    cases x <;> simp only [Signer.step, choose, allocate] at released <;>
      (repeat' split at released) <;> try contradiction
  rename_i r pl req record bottom
  cases released
  have depth := (plan_dimensions (p := p) (pl := pl) valid).1
  rw [bottom, List.length_nil, Nat.add_zero] at depth
  refine ⟨pl, req, rfl, congrArg Work.calling ok.2.1, bottom,
    verify_records hashes inst root key depth ok.2.2 ok.1.parents ?_⟩
  exact ⟨n, pl, req, by simp [Plan.call, bottom], honest⟩

/-- Each input is checked against the state reached by the preceding
inputs, so a cached parent needs no new return during reuse. -/
def HonestInputs (hashes : Hashes Id) (inst : Instance p) (root : Root) :
    Machine → List Input → Prop
  | _, [] => True
  | M, x :: xs =>
    inst.HonestInput hashes root M x ∧ HonestInputs hashes inst root (Signer.step p M x).machine xs

private theorem request_source {M : Machine} {x : Input} {req : Request}
    (held : (Signer.step p M x).machine.work.request? = some req) :
    x = .sign req ∨ M.work.request? = some req := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [Signer.step, choose, allocate] at held <;>
    (repeat' split at held) <;> simp_all [Work.request?]

/-- Locate each signature in the executable run. The request either came
from an earlier sign input in this list or was in flight at its start. -/
theorem verify_run {M : Machine} {xs : List Input} {bytes : Bytes}
    (key : inst.root hashes = some root) (before : inst.FromRoot hashes root M)
    (honest : inst.HonestInputs hashes root M xs)
    (released : Output.signature bytes ∈ (Signer.run p M xs).outputs) :
    ∃ pre x post pl req, xs = pre ++ x :: post ∧
      (Input.sign req ∈ pre ∨ M.work.request? = some req) ∧
      (Signer.run p M pre).machine.state.phase = .reserved pl req ∧
      (Signer.step p (Signer.run p M pre).machine x).output = .signature bytes ∧
      pl.remaining = [] ∧ verify hashes root.bytes req.context req.message bytes =
        some pl.address := by
  induction xs generalizing M with
  | nil => simp [Signer.run] at released
  | cons x xs ih =>
    simp only [Signer.run, List.mem_cons] at released
    rcases released with now | later
    · obtain ⟨pl, req, reserved, calling, bottom, ok⟩ :=
        verify_release key before honest.1 now.symm
      exact ⟨[], x, xs, pl, req, rfl, .inr (by rw [calling]; rfl), reserved, now.symm, bottom, ok⟩
    · obtain ⟨pre, y, post, pl, req, rfl, source, reserved, stepEq, bottom, ok⟩ :=
        ih (.step before honest.1) honest.2 later
      refine ⟨x :: pre, y, post, pl, req, rfl, ?_, reserved, stepEq, bottom, ok⟩
      rcases source with earlier | held
      · exact .inl (List.mem_cons_of_mem _ earlier)
      rcases request_source held with rfl | old
      · exact .inl (List.mem_cons_self ..)
      · exact .inr old

end Cylor.Crypto.V3.Instance
