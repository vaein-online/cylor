/-
Compose publisher requests from key generation through stops and
reopens. Between requests the signer is either idle or stopped. The
publisher can also be closed with an idle signer after a row write.
-/
import Cylor.PublisherEffects

namespace Cylor.Publisher

open Host

/-- A completed request. A failed request closes the owner and has no
client report in Publisher.step. -/
inductive RequestRun (cfg : Config) (check : Check) (book : Archive) (M : Signer.Machine) :
    List Effect → List Report → Bool → Prop where
  | publish (h : Exec cfg check (.publish app k doc) book M es reply) :
      RequestRun cfg check book M es (published app k reply) (!reply.clean)
  | plain (h : Exec cfg check (.plain r) book M es reply) :
      RequestRun cfg check book M es (plainReply reply) (!reply.clean)
  | read (h : Exec cfg check (.recover app k) book M es reply) :
      RequestRun cfg check book M es (recovered reply) false

/-- Inputs of the one logical signer, client reports, ledger, signer and
closed flag. Each restart loads the stored branch of the interrupted
owner. An already stopped signer needs only recovery. -/
inductive Runs (cfg : Config) (check : Check) :
    List Signer.Input → List Report → Archive → Signer.Machine → Bool → Prop where
  | start : Runs cfg check [] [] initial.book Signer.start false
  | request (prior : Runs cfg check xs rs book M false)
      (one : RequestRun cfg check book M es ss closed) :
      Runs cfg check (xs ++ inputs es) (rs ++ ss) (stored book es)
        (Signer.run cfg.profile M (inputs es)).machine closed
  | interrupt (prior : Runs cfg check xs rs book M closed) :
      Runs cfg check (xs ++ [.interrupt]) rs book
        (Signer.step cfg.profile M .interrupt).machine true
  | restart (prior : Runs cfg check xs rs book M true) (halt : M.state.phase = .stopped c) :
      Runs cfg check (xs ++ [.recover]) rs book
        (Signer.step cfg.profile M .recover).machine false

variable {cfg : Config} {check : Check} {book : Archive} {M : Signer.Machine}
  {xs : List Signer.Input} {rs : List Report} {closed : Bool}

theorem request_steps
    (one : RequestRun cfg check book (Signer.resume n c) es rs closed) :
    Matches cfg book n c es rs ∧ closed = rs.isEmpty := by
  cases one with
  | @publish _ _ _ _ reply h =>
    exact ⟨publish_steps h, by cases reply <;> rfl⟩
  | @plain _ _ reply h => exact ⟨plain_steps h, by cases reply <;> rfl⟩
  | read h =>
    refine ⟨recover_steps h, ?_⟩
    cases h with
    | view tail =>
      simp only [Program.recover, View.of] at tail
      split at tail <;> cases tail <;> rfl

private theorem run_append (p : Wire.Profile) (M : Signer.Machine) (xs ys : List Signer.Input) :
    let a := Signer.run p M xs
    let b := Signer.run p a.machine ys
    let both := Signer.run p M (xs ++ ys)
    both.machine = b.machine ∧
      Signer.called both.outputs = Signer.called a.outputs ++ Signer.called b.outputs := by
  induction xs generalizing M with
  | nil => simp [Signer.run, Signer.called]
  | cons x xs ih =>
    specialize ih (Signer.step p M x).machine
    simp only [List.cons_append, Signer.run]
    cases (Signer.step p M x).output <;> simp [Signer.called, ih.1, ih.2]

private def stateOf (book : Archive) (M : Signer.Machine) (closed : Bool) : State :=
  let c := M.state.phase.stored
  ⟨book, if closed then .stopped c else .ready c⟩

private def Resting (M : Signer.Machine) (closed : Bool) : Prop :=
  (∃ n c, M = Signer.resume n c) ∨
  (closed = true ∧ ∃ n c, M = stopped n c)

private theorem interrupt (path : Steps cfg true initial ⟨book, ph⟩ rs qs) :
    Steps cfg true initial ⟨book, .stopped ph.stored⟩ rs qs := by
  have h : step cfg ⟨book, ph⟩ .interrupt = stop book ph.stored := rfl
  simpa [stop, visible, entered] using path.append (.cons h .nil)

private theorem restart (path : Steps cfg true initial ⟨book, .stopped c⟩ rs qs) :
    Steps cfg true initial ⟨book, .ready c⟩ rs qs := by
  have h : step cfg ⟨book, .stopped c⟩ .restart = (⟨book, .ready c⟩, .restarted) := rfl
  simpa [visible, entered] using path.append (.cons h .nil)

private theorem paired (h : Runs cfg check xs rs book M closed) :
    let run := Signer.run cfg.profile Signer.start xs
    run.machine = M ∧ Resting M closed ∧
      Steps cfg true initial (stateOf book M closed) rs (Signer.called run.outputs) := by
  induction h with
  | start => exact ⟨rfl, .inl ⟨0, .next 0, rfl⟩, .nil⟩
  | @request xs rs book M es ss closed _ one ih =>
    obtain ⟨same, ready, path⟩ := ih
    rcases ready with ⟨n, c, rfl⟩ | ⟨bad, _⟩
    · obtain ⟨⟨steps, last⟩, rfl⟩ := request_steps one
      obtain ⟨machine, calls⟩ := run_append cfg.profile Signer.start xs (inputs es)
      rw [same] at machine calls
      dsimp only
      rw [calls]
      refine ⟨machine, ?_, path.append steps.includeRequest⟩
      rcases last with idle | ⟨empty, halt⟩
      · exact .inl ⟨_, _, idle⟩
      · exact .inr ⟨by rw [empty]; rfl, _, _, halt⟩
    · contradiction
  | @interrupt xs rs book M closed _ ih =>
    obtain ⟨same, ready, path⟩ := ih
    obtain ⟨machine, calls⟩ := run_append cfg.profile Signer.start xs [.interrupt]
    rw [same] at machine calls
    dsimp only
    rw [calls]
    rcases ready with ⟨n, c, rfl⟩ | ⟨_, n, c, rfl⟩ <;> cases closed <;> try contradiction
    all_goals
      simp [Signer.run, Signer.step, Signer.choose, Signer.resume, stopped, Allocator.run,
        Allocator.step, Allocator.Phase.stored, Signer.called] at machine ⊢
      exact ⟨machine, .inr ⟨rfl, _, _, rfl⟩, interrupt path⟩
  | @restart xs rs book M c _ halt ih =>
    obtain ⟨same, ready, path⟩ := ih
    rcases ready with ⟨n, b, rfl⟩ | ⟨_, n, b, rfl⟩
    · contradiction
    obtain ⟨machine, calls⟩ := run_append cfg.profile Signer.start xs [.recover]
    rw [same] at machine calls
    dsimp only
    rw [calls]
    simp [Signer.run, Signer.step, Signer.choose, stopped, Allocator.run,
      Allocator.step, Signer.called] at machine ⊢
    exact ⟨machine, .inl ⟨_, _, rfl⟩, restart path⟩

/-- Every run replays. The same publisher commands give all the rows,
the branch, ready/stopped status and client reports, and the entries
into XMSS in the order of Signer.run on the actual signer inputs. -/
theorem replay (h : Runs cfg check xs rs book M closed) :
    let signer := Signer.run cfg.profile Signer.start xs
    signer.machine = M ∧ ∃ cmds,
      run cfg initial cmds = ⟨book, if closed then .stopped signer.machine.state.phase.stored
        else .ready signer.machine.state.phase.stored⟩ ∧
      reports cfg initial cmds = rs ∧ calls cfg initial cmds = Signer.called signer.outputs := by
  obtain ⟨same, _, path⟩ := paired h
  dsimp only
  rw [same]
  exact ⟨rfl, path.replay⟩

end Cylor.Publisher
