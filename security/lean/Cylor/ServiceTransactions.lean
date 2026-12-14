/-
The contract observes one root and one provisioned reader. The port
supplies a locked, current snapshot of the relevant fields. Credentials,
SQL row representations and the external version mark are not model data.
-/
import Cylor.ServicePorts
import Cylor.ServiceReplay

namespace Cylor.Service

open Backend (Config Owner ReaderKey Evidence Checkpoint Change Report)
open Publisher (Write)

/-- The session admitted by the executable, including its gate and
generation. The payload can be the native Live session. -/
theorem admitted_iff (free mode) (owner : α → Owner) (actor l) :
    admit free mode owner actor = .ok l ↔
      free = true ∧ mode = .live l ∧ actor = owner l := by
  cases free <;> cases mode <;> simp [admit]
  split <;> simp_all
  rintro rfl
  assumption

structure Protected where
  owner : Owner
  branch : Allocator.Branch
  book : Publisher.Archive
  reader : Checkpoint

namespace Protected

/-- Relation at request boundaries. A stopped authority has no session.
Only the store knows the current owner and branch until recovery. -/
def model (s : Protected) : Status Unit → Backend.State
  | .live _ => held s.owner s.reader ⟨s.book, .ready s.branch⟩
  | .stopped => held s.owner s.reader ⟨s.book, .stopped s.branch⟩
  | .retired => { held s.owner s.reader ⟨s.book, .stopped s.branch⟩ with retired := true }

def ready (s : Protected) := s.model (.live ())

/-- The environmental bit describes the store on a subsequent trusted
load. It never selects the reply on an unconfirmed write. -/
def settle (s next : Protected) (ok : Report) : Write → Backend.Result
  | .acknowledged => (next.ready, ok)
  | .uncertain landed => ((if landed then next else s).model .stopped, .publisher .stopped)

def rotate (s : Protected) (principal : Nat) (w : Write) : Backend.Result :=
  let owner := successor s.owner principal
  s.settle { s with owner } (.owner owner) w

def handoff (s : Protected) (expected : Owner) (principal : Nat) (w : Write) : Backend.Result :=
  match admit true (.live s.owner) id expected with
  | .ok _ => s.rotate principal w
  | .error _ => (s.ready, .publisher .refused)

def recover (s : Protected) (facts : Evidence) (w : Write) : Backend.Result :=
  match recovery (α := Unit) .stopped facts with
  | .ok _ => s.rotate s.owner.principal w
  | .error _ => (s.model .stopped, .publisher .stopped)

def load (s : Protected) (cfg : Config) (key : ReaderKey) : Backend.Result :=
  (s.ready, if pinned key cfg.key then .loaded s.reader else .publisher .refused)

/-- The cache is either stale or holds the checkpoint of this version.
The full checkpoint need not be read from the database a second time. -/
def save (s : Protected) (cfg : Config) (key : ReaderKey) (c : Checkpoint)
    (change : Change) (w : Write) : Backend.Result :=
  if pinned key cfg.key then
    match planSave cfg.signer.profile key.archive s.reader.version c change with
    | .staleVersion => (s.ready, .staleVersion)
    | .refused => (s.ready, .publisher .refused)
    | .write next => s.settle { s with reader := next } (.saved next.version) w
  else (s.ready, .publisher .refused)

variable (s : Protected) (cfg : Config)

theorem handoff_step (expected principal w) :
    Backend.step cfg s.ready (.handoff expected principal w) = s.handoff expected principal w := by
  by_cases h : expected = s.owner
  · subst expected
    cases w with
    | acknowledged => simp [Backend.step, ready, model, handoff, admit, held]; rfl
    | uncertain b => cases b <;> simp [Backend.step, ready, model, handoff, admit, held] <;> rfl
  · simp [Backend.step, ready, model, handoff, admit, held, h]; rfl

theorem recover_step (facts w) :
    Backend.step cfg (s.model .stopped) (.recover facts w) = s.recover facts w := by
  simp only [Backend.step, model, held, Bool.false_eq_true, if_false, recover, recovery]
  split
  · cases w with
    | acknowledged => rfl
    | uncertain b => cases b <;> rfl
  · rfl

theorem load_step (key) :
    Backend.step cfg s.ready (.request s.owner (.load key)) = s.load cfg key := by
  simp [ready, model, held, Backend.step, load, pinned]
  change (if key = cfg.key then (s.ready, Report.loaded s.reader) else
    (s.ready, Report.publisher .refused)) = _
  split <;> simp_all [ready, model, held]

private theorem plan_eq (c change) :
    planSave cfg.signer.profile cfg.key.archive c.version c change =
      match Backend.update cfg c change with
      | none => Save.refused
      | some next => Save.write next := by
  unfold planSave
  rw [if_neg (by simp)]
  cases change <;> rfl

theorem save_step (key c change w) (cache : c.version = s.reader.version → c = s.reader) :
    Backend.step cfg s.ready (.request s.owner (.save key c.version change w)) =
      s.save cfg key c change w := by
  simp only [Backend.step, show s.ready.retired = false from rfl, Bool.false_eq_true,
    if_false, show s.ready.owner = s.owner from rfl, ne_eq, not_true_eq_false]
  change (if key ≠ cfg.key then (s.ready, Report.publisher .refused)
    else if c.version ≠ s.reader.version then (s.ready, Report.staleVersion)
    else match Backend.update cfg s.reader change with
      | none => (s.ready, Report.publisher .refused)
      | some _ => _) = _
  by_cases keyEq : key = cfg.key
  · subst key
    by_cases same : c.version = s.reader.version
    · specialize cache same
      subst c
      simp [save, pinned, plan_eq]
      cases Backend.update cfg s.reader change with
      | none => rfl
      | some next =>
        cases w with
        | acknowledged => rfl
        | uncertain b => cases b <;> rfl
    · simp [save, pinned, planSave, same, Ne.symm same]
  · simp [save, pinned, keyEq]

/-- Stop also covers a crash or failed port between *any* two effects,
including after the row commit but before delivery. -/
theorem interrupt_step (p : Publisher.State) (calling : Bool) :
    Backend.step cfg { held s.owner s.reader p with calling } .interrupt =
      ({ s with branch := p.phase.stored, book := p.book }.model .stopped,
        .publisher .stopped) := rfl

theorem stop_step (mode) :
    (Backend.step cfg (s.model mode) .interrupt).1 = s.model mode.halt := by
  cases mode <;> rfl

/-- The mirror in PostgreSQL cannot affect the decision. An unconfirmed
directory change is a stop. If the seed is absent on reopen the stop
is followed by retirement, before any recovery can be admitted. -/
theorem retire_step (mode) (confirmed : Bool) :
    (Backend.step cfg (s.model mode) (if confirmed then .retire else .interrupt)).1 =
      s.model (mode.afterRetire confirmed) := by
  cases mode <;> cases confirmed <;> rfl

theorem reopen_step (hasSeed : Bool) :
    (Backend.step cfg (s.model .stopped) (if hasSeed then .interrupt else .retire)).1 =
      s.model (onOpen hasSeed) := by
  cases hasSeed <;> rfl

theorem stale_refused (owner : α → Owner) (l : α) (current : owner l = s.owner)
    (actor action) (stale : actor ≠ s.owner) :
    admit true (.live l) owner actor = .error .refused ∧
    Backend.step cfg s.ready (.request actor action) = (s.ready, .publisher .refused) :=
  ⟨by simp [admit, current, stale], Backend.stale_refused _ _ _ _ rfl stale⟩

theorem stopped_refused (owner : α → Owner) (actor action) :
    admit true .stopped owner actor = .error .stopped ∧
    Backend.step cfg (s.model .stopped) (.request actor action) =
      (s.model .stopped, .publisher .refused) :=
  ⟨rfl, Backend.stopped_refused _ _ _ _ _ rfl rfl rfl⟩

theorem retired_terminal (owner : α → Owner) (actor event) :
    admit true .retired owner actor = .error .retired ∧
    Backend.step cfg (s.model .retired) event = (s.model .retired, .retired) :=
  ⟨rfl, Backend.retired_terminal _ _ _ rfl⟩

end Protected
end Cylor.Service
