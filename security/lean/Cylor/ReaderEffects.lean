/-
Runs of the native reader program. The shelf tells the program only
whether it confirmed a write. The trace also records what survived.
-/
import Cylor.Reading
import Cylor.Coverage

namespace Cylor.Reader

open Host

inductive Outcome where
  | confirmed
  | uncertain (landed : Bool)

def Outcome.answer : Outcome → Bool
  | .confirmed => true
  | .uncertain _ => false

def Outcome.durable (w : Outcome) (old new : α) : α :=
  match w with
  | .confirmed | .uncertain true => new
  | .uncertain false => old

/-- The first two fields belong to one reader. The last two survive it. -/
structure State where
  free : Bool
  checkpoint : Checkpoint
  image : Stored
  evidence : List Evidence

inductive Effect where
  | take (free : Bool)
  | read (c : Checkpoint)
  | check (c : Checkpoint) (r : Record) (d : Delivery)
  | save (image : Stored) (w : Outcome)
  | keep (evidence : Evidence) (w : Outcome)
  | restore (image : Stored)
  | install (c : Checkpoint)
  | release

structure Result (α : Type) where
  effects : List Effect
  state : State
  reply : α

private def recordEffect (e : Effect) (rest : Result α) : Result α :=
  { rest with effects := e :: rest.effects }

/-- Interpret the same effects as HistoryReader.drive with deterministic
checks. Each request makes at most one write, as the traces below show.
Only the shelf sees which image or tuple survived a lost answer. -/
def execute (cfg : Config) (w : Outcome) (s : State) : Program α → Result α
  | .done reply => ⟨[], s, reply⟩
  | .take next => recordEffect (.take s.free)
      (execute cfg w { s with free := false } (next s.free))
  | .read next => recordEffect (.read s.checkpoint) (execute cfg w s (next s.checkpoint))
  | .check c r d next => recordEffect (.check c r d)
      (execute cfg w s (next (receiveM cfg cfg.checks c r d)))
  | .save image next => recordEffect (.save image w)
      (execute cfg w { s with image := w.durable s.image image } (next w.answer))
  | .keep ev next => recordEffect (.keep ev w)
      (execute cfg w { s with evidence := w.durable s.evidence (s.evidence ++ [ev]) } (next w.answer))
  | .restore image next => recordEffect (.restore image)
      (execute cfg w s (next (reopenM cfg cfg.checks image)))
  | .install c next => recordEffect (.install c) (execute cfg w { s with checkpoint := c } next)
  | .release next => recordEffect .release (execute cfg w { s with free := true } next)

variable {cfg : Config} {c next : Checkpoint} {r : Record} {d : Delivery}
  {kind : Advance} {e : Entry} {ev : Evidence} {reason : Rejection}

/-- Neither request can read even the old checkpoint. Both leave the same
closed state for the next request. -/
theorem closed_requests (cfg : Config) (w : Outcome) (c image log r d) :
    let s : State := ⟨false, c, image, log⟩
    execute cfg w s (.receive cfg r d) = ⟨[.take false], s, .closed⟩ ∧
    execute cfg w s .current = ⟨[.take false], s, none⟩ := by
  exact ⟨rfl, rfl⟩

theorem current_open (cfg : Config) (w : Outcome) (c image log) :
    let s : State := ⟨true, c, image, log⟩
    execute cfg w s .current = ⟨[.take true, .read c, .release], s, some c⟩ := rfl

theorem save_confirmed (h : receiveM cfg cfg.checks c r d = (next, .accept kind e)) (image log) :
    execute cfg .confirmed ⟨true, c, image, log⟩ (.receive cfg r d) =
      ⟨[.take true, .read c, .check c r d, .save (save cfg next) .confirmed, .install next, .release],
       ⟨true, next, save cfg next, log⟩, .decision (.accept kind e)⟩ := by
  simp only [Program.receive, execute, h]
  rfl

theorem save_unconfirmed (h : receiveM cfg cfg.checks c r d = (next, .accept kind e))
    (image log landed) :
    let w := Outcome.uncertain landed
    execute cfg w ⟨true, c, image, log⟩ (.receive cfg r d) =
      ⟨[.take true, .read c, .check c r d, .save (save cfg next) w],
       ⟨false, c, w.durable image (save cfg next), log⟩, .storageError⟩ := by
  simp only [Program.receive, execute, h]
  rfl

theorem reject_order (h : receiveM cfg cfg.checks c r d = (next, .reject reason)) (w image log) :
    let s : State := ⟨true, c, image, log⟩
    execute cfg w s (.receive cfg r d) =
      ⟨[.take true, .read c, .check c r d, .release], s, .decision (.reject reason)⟩ := by
  simp only [Program.receive, execute, h]
  rfl

theorem conflict_order (h : receiveM cfg cfg.checks c r d = (next, .conflict ev)) (w image log) :
    execute cfg w ⟨true, c, image, log⟩ (.receive cfg r d) =
      ⟨[.take true, .read c, .check c r d, .keep ev w, .release],
       ⟨true, c, image, w.durable log (log ++ [ev])⟩,
       if w.answer then .decision (.conflict ev) else .storageError⟩ := by
  simp only [Program.receive, execute, h]
  cases w <;> rfl

/-- The host passes only the pinned scope and genesis. As for receiveM,
the two checks are supplied separately by the driver. -/
theorem Program.receive_frame (cfg : Config) (r d) :
    Program.receive (frame cfg.scope cfg.genesis) r d = Program.receive cfg r d := rfl

/-- **Only a confirmed save can install a checkpoint or return an
acceptance.** Observing either determines both, and the exact image,
decision and order of effects, from any starting state. -/
theorem receive_order (cfg : Config) (w : Outcome) (s : State) (r d) :
    let result := execute cfg w s (.receive cfg r d)
    ((∃ x, Effect.install x ∈ result.effects) ∨
      (∃ k a, result.reply = .decision (.accept k a))) →
    ∃ next kind e, s.free = true ∧ w = .confirmed ∧
      receiveM cfg cfg.checks s.checkpoint r d = (next, .accept kind e) ∧
      result = ⟨[.take true, .read s.checkpoint, .check s.checkpoint r d,
                  .save (save cfg next) .confirmed, .install next, .release],
                ⟨true, next, save cfg next, s.evidence⟩, .decision (.accept kind e)⟩ := by
  rcases s with ⟨free, c, image, log⟩
  dsimp only
  cases free with
  | false =>
    rw [(closed_requests cfg w c image log r d).1]
    simp
  | true =>
    cases h : receiveM cfg cfg.checks c r d with
    | mk next out =>
      cases out with
      | reject => rw [reject_order h]; simp
      | conflict => rw [conflict_order h]; split <;> simp
      | accept kind e =>
        cases w with
        | uncertain => rw [save_unconfirmed h]; simp
        | confirmed => exact fun _ => ⟨next, kind, e, rfl, rfl, rfl, save_confirmed h image log⟩

/-- Restart uses a fresh reader, never the checkpoint field of the old
one. The caller gives it the surviving shelf image. -/
def restart (cfg : Config) (w : Outcome) (s : State) : Result Bool :=
  execute cfg w ⟨false, initial, s.image, s.evidence⟩ (.reopen s.image)

theorem reopen_order (cfg : Config) (w : Outcome) (s : State) :
    restart cfg w s = match reopenM cfg cfg.checks s.image with
      | none => ⟨[.restore s.image], ⟨false, initial, s.image, s.evidence⟩, false⟩
      | some c => ⟨[.restore s.image, .install c, .release], ⟨true, c, s.image, s.evidence⟩, true⟩ := by
  simp only [restart, Program.reopen, execute]
  cases reopenM cfg cfg.checks s.image <;> rfl

/-- From a shelf in sync with the reader, either unconfirmed outcome
reopens at exactly the surviving checkpoint, with its own coverage trace. -/
theorem resume_unconfirmed {xs} (prior : Represents cfg c xs)
    (h : receiveM cfg cfg.checks c r d = (next, .accept kind e)) (log landed w) :
    let after := (execute cfg (.uncertain landed) ⟨true, c, save cfg c, log⟩ (.receive cfg r d)).state
    let survived := if landed then next else c
    Represents cfg survived (if landed then e :: xs else xs) ∧
      restart cfg w after =
        ⟨[.restore (save cfg survived), .install survived, .release],
          ⟨true, survived, save cfg survived, log⟩, true⟩ := by
  have advanced := step_represents prior r d.options
  simp only [← receiveM_eq, h, traceStep] at advanced
  simp only [save_unconfirmed h, reopen_order, reopenM_eq]
  cases landed
  · exact ⟨prior, by simp [Outcome.durable, reopen_exact prior]⟩
  · exact ⟨advanced, by simp [Outcome.durable, reopen_exact advanced]⟩

end Cylor.Reader
