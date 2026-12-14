/-
A publisher's call of the v3 signer. Translate the actual inputs of
Signer.run, including every parent activation, into Publisher.step.
-/
import Cylor.Publishing
import Cylor.PublisherTrace

namespace Cylor.Publisher

open Allocator (Branch Plan Request Call plan)
open Host

/-- Only these reports cross the interface to a client. A failure stops
the run without delivering a result. -/
def visible : Report → List Report
  | r@.refused | r@.conflict | r@.exhausted | r@(.plain _) | r@(.published ..) | r@(.recovered _) => [r]
  | _ => []

/-- Only the supervisor can reopen a stopped publisher. A single
request, including a continuation after activation, has no restart. -/
def permitted (restarts : Bool) : Command → Bool
  | .restart => restarts
  | _ => true

/-- A path of the abstract publisher, with its replies and XMSS calls. -/
inductive Steps (cfg : Config) (restarts : Bool) :
    State → State → List Report → List Call → Prop where
  | nil : Steps cfg restarts s s [] []
  | cons {cmd : Command} (first : step cfg s cmd = (u, r)) (rest : Steps cfg restarts u t rs qs)
      (allowed : permitted restarts cmd = true := by rfl) :
      Steps cfg restarts s t (visible r ++ rs) (entered r ++ qs)

variable {cfg : Config} {book : Archive} {job : Job} {n : Nat} {restarts : Bool}

theorem Steps.append (a : Steps cfg restarts s t rs qs) (b : Steps cfg restarts t u ss cs) :
    Steps cfg restarts s u (rs ++ ss) (qs ++ cs) := by
  induction a with
  | nil => exact b
  | cons first _ allowed ih =>
    rw [List.append_assoc, List.append_assoc]
    exact .cons first (ih b) allowed

theorem Steps.includeRequest (h : Steps cfg false s t rs qs) : Steps cfg true s t rs qs := by
  induction h with
  | nil => exact .nil
  | @cons _ _ _ _ _ _ cmd first _ _ ih => exact .cons first ih (by cases cmd <;> rfl)

def reports (cfg : Config) (s : State) : List Command → List Report
  | [] => []
  | cmd :: rest => visible (step cfg s cmd).2 ++ reports cfg (step cfg s cmd).1 rest

theorem Steps.replay (h : Steps cfg restarts s t rs qs) :
    ∃ cmds, run cfg s cmds = t ∧ reports cfg s cmds = rs ∧ calls cfg s cmds = qs := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | @cons _ _ _ _ _ _ cmd first _ _ ih =>
    obtain ⟨cmds, ht, hr, hq⟩ := ih
    refine ⟨cmd :: cmds, ?_⟩
    simp only [run, List.foldl_cons] at ht ⊢
    simp only [reports, calls, first, ht, hr, hq, and_self]

/-- The environment answers the effect the signer requested. An
interrupted write records its real outcome, even when the host cannot
know it. A failed encoding check can stop even a released signature. -/
inductive Answer : Signer.Output → Signer.Input → Prop where
  | write : Answer (.persist branch) (.wrote w)
  | enter : Answer (.reserved address) .enter
  | returned : Answer (.call q) (.returned record)
  | fenced : Answer (.reserved address) .interrupt
  | lost : Answer (.call q) .interrupt
  | withheld : Answer (.signature sig) .interrupt

inductive Failure : Reply → Prop where
  | storage : Failure .storageError
  | fenced : Failure .lostOwnership
  | closed : Failure .closed
  | failed : Failure (.failed reason)

/-- One session request, from a signer output through the remaining
inputs. The address on release is read from the preceding reservation,
as in the host's tap. No publisher commands occur in this definition. -/
inductive Dialogue (p : Wire.Profile) : Signer.Machine → Signer.Output → Option (List Nat) →
    List Signer.Input → Reply → Option (List Nat) → Prop where
  | released : Dialogue p M (.signature sig) a [] (.signature sig) a
  | exhausted : Dialogue p M .exhausted a [] .exhausted none
  | refused : Dialogue p M .refused a [] .refused none
  | stopped (h : Failure reply) : Dialogue p M .stopped a [] reply none
  | next (answer : Answer out x)
      (rest : Dialogue p (Signer.step p M x).machine (Signer.step p M x).output
        (releaseAddress M) xs reply addr) :
      Dialogue p M out a (x :: xs) reply addr

def SessionRun (p : Wire.Profile) (M : Signer.Machine) (r : Request)
    (xs : List Signer.Input) (reply : Reply) (addr : Option (List Nat)) : Prop :=
  let first := Signer.step p M (.sign r)
  Dialogue p first.machine first.output (releaseAddress M) xs reply addr

/-- After any activation, resubmitting this job still consults the
allocator with exactly the same request. -/
structure Admitted (cfg : Config) (book : Archive) (job : Job) : Prop where
  fits : Fits (job.request cfg book).context ∧ Fits (job.request cfg book).message
  reserve : ∀ c w, step cfg ⟨book, .ready c⟩ (.submit job w) = Publisher.reserve cfg book c job w

def signature (cfg : Config) (pl : Plan) (record : Bytes) : Bytes :=
  cfg.profile.toByte :: (pl.parents.flatten ++ record)

def stopped (n : Nat) (c : Branch) : Signer.Machine := ⟨⟨n+1, .stopped c⟩, .idle⟩

/-- The two machines between effects. The publisher waits in 'reserved'
while XMSS runs. At release the signer is idle but the publisher still
owes a finish, which for history is the row write. -/
private inductive Aligned (cfg : Config) (book : Archive) (job : Job) (n : Nat) :
    Phase → Signer.Machine → Signer.Output → Option (List Nat) → List Report → Prop where
  | reserving (chosen : plan cfg.shape c = some pl) :
      Aligned cfg book job n (.ready c)
        ⟨⟨n, .idle c⟩, .reserving (job.request cfg book)⟩ (.persist pl.burn) a []
  | reserved : Aligned cfg book job n (.reserved pl job)
      ⟨⟨n, .reserved pl (job.request cfg book)⟩, .reserved (job.request cfg book)⟩
      (.reserved pl.address) a []
  | calling : Aligned cfg book job n (.reserved pl job)
      ⟨⟨n, .reserved pl (job.request cfg book)⟩, .calling (job.request cfg book)⟩
      (.call (pl.call (job.request cfg book))) a []
  | activating (parent : pl.remaining ≠ []) :
      Aligned cfg book job n (.signed pl job record)
        ⟨⟨n, .signed pl record⟩, .activating (job.request cfg book)⟩ (.persist (pl.install record)) a []
  | released (bottom : pl.remaining = []) :
      Aligned cfg book job n (.signed pl job record) (Signer.resume n pl.burn)
        (.signature (signature cfg pl record)) (some pl.address) []
  | exhausted : Aligned cfg book job n (.ready c) (Signer.resume n c) .exhausted a [.exhausted]
  | halted : Aligned cfg book job n (.stopped c) (stopped n c) .stopped a []

/-- The last output and both states of a completed signing request. -/
inductive Signed (cfg : Config) (job : Job) (n : Nat) :
    Phase → Signer.Machine → Reply → Option (List Nat) → List Report → Prop where
  | released (bottom : pl.remaining = []) :
      Signed cfg job n (.signed pl job record) (Signer.resume n pl.burn)
        (.signature (signature cfg pl record)) (some pl.address) []
  | exhausted : Signed cfg job n (.ready c) (Signer.resume n c) .exhausted none [.exhausted]
  | halted (failed : Failure reply) : Signed cfg job n (.stopped c) (stopped n c) reply none []

private def Progress (cfg : Config) (book : Archive) (job : Job) (n : Nat)
    (ph : Phase) (M : Signer.Machine) (out : Signer.Output) (a : Option (List Nat))
    (qs : List Call) : Prop :=
  ∃ ph' rs, Steps cfg false ⟨book, ph⟩ ⟨book, ph'⟩ rs qs ∧ Aligned cfg book job n ph' M out a rs

private theorem allocate (ok : Admitted cfg book job) (n c a) :
    let d := Signer.allocate cfg.shape n c (job.request cfg book)
    Progress cfg book job n (.ready c)
      ⟨(Allocator.run cfg.shape ⟨n, .idle c⟩ d.2.2).1, d.1⟩ d.2.1 a [] := by
  cases chosen : plan cfg.shape c with
  | some pl =>
    simp only [Signer.allocate, chosen]
    exact ⟨_, _, .nil, .reserving chosen⟩
  | none =>
    have endOfBranch := ok.reserve c .acknowledged
    simp only [reserve, chosen] at endOfBranch
    simp [Signer.allocate, chosen, Allocator.run, Allocator.step]
    exact ⟨_, _, .cons endOfBranch .nil, .exhausted⟩

private theorem submit_sign (ok : Admitted cfg book job) (n c) :
    let r := Signer.step cfg.profile (Signer.resume n c) (.sign (job.request cfg book))
    Progress cfg book job n (.ready c) r.machine r.output none [] := by
  simp only [Signer.step, Signer.choose, Signer.resume, Signing.admissible,
    decide_eq_true_eq, if_pos ok.fits]
  exact allocate ok n c none

private theorem advance (ok : Admitted cfg book job)
    (sync : Aligned cfg book job n ph M out a rs) (answer : Answer out x) :
    rs = [] ∧ Progress cfg book job n ph (Signer.step cfg.profile M x).machine
      (Signer.step cfg.profile M x).output (releaseAddress M) (Signer.called [out]) := by
  cases sync with
  | @reserving c pl a chosen =>
    cases answer with
    | write =>
      rename_i w
      have h := ok.reserve c w
      simp only [reserve, chosen] at h
      change plan (Signer.shape cfg.profile) c = some pl at chosen
      cases w with
      | acknowledged =>
        simp [Signer.step, Signer.choose, chosen, Allocator.run, Allocator.step]
        exact ⟨_, _, .cons h .nil, .reserved⟩
      | uncertain landed =>
        cases landed <;>
          simp [Signer.step, Signer.choose, chosen, Allocator.run, Allocator.step,
            Allocator.Phase.stored] <;>
          exact ⟨_, _, .cons h .nil, .halted⟩
  | reserved =>
    cases answer with
    | enter => exact ⟨rfl, _, _, .nil, .calling⟩
    | fenced =>
      simp [Signer.step, Signer.choose, Allocator.run, Allocator.step, Allocator.Phase.stored]
      exact ⟨_, _, .cons (cmd := .interrupt) rfl .nil, .halted⟩
  | @calling pl a =>
    cases answer with
    | returned =>
      rename_i record
      have h := invoke_withheld cfg book pl job record
      by_cases bottom : pl.remaining = []
      · simp [Signer.step, Signer.choose, bottom, Allocator.run, Allocator.step]
        exact ⟨_, _, .cons h .nil, .released bottom⟩
      · simp [Signer.step, Signer.choose, bottom, Allocator.run, Allocator.step]
        exact ⟨_, _, .cons h .nil, .activating bottom⟩
    | lost =>
      simp [Signer.step, Signer.choose, Allocator.run, Allocator.step, Allocator.Phase.stored]
      exact ⟨_, _, .cons (invoke_withheld cfg book pl job [])
        (.cons (cmd := .interrupt) rfl .nil), .halted⟩
  | @activating pl record a parent =>
    cases answer with
    | write =>
      rename_i w
      cases w with
      | acknowledged =>
        have h : step cfg ⟨book, .signed pl job record⟩ (.finish .acknowledged) =
            (⟨book, .ready (pl.install record)⟩, .activated) := by simp [step, finish, parent]
        obtain ⟨ph', rs', steps, aligned⟩ := allocate ok n (pl.install record) none
        simp [Signer.step, Signer.choose, parent, Allocator.run, Allocator.step]
        exact ⟨_, _, .cons h steps, aligned⟩
      | uncertain landed =>
        have h : step cfg ⟨book, .signed pl job record⟩ (.finish (.uncertain landed)) =
            stop book (if landed then pl.install record else pl.burn) := by
          cases landed <;> simp [step, finish, parent]
        cases landed <;>
          simp [Signer.step, Signer.choose, parent, Allocator.run, Allocator.step,
            Allocator.Phase.stored] <;>
          exact ⟨_, _, .cons h .nil, .halted⟩
  | released bottom =>
    cases answer
    simp [Signer.step, Signer.choose, Signer.resume, Allocator.run, Allocator.step,
      Allocator.Phase.stored]
    exact ⟨_, _, .cons (cmd := .interrupt) rfl .nil, .halted⟩
  | exhausted | halted => cases answer

private theorem dialogue_steps (ok : Admitted cfg book job)
    (sync : Aligned cfg book job n ph M out a rs)
    (h : Dialogue cfg.profile M out a xs reply addr) :
    let run := Signer.run cfg.profile M xs
    ∃ ph' rs', Steps cfg false ⟨book, ph⟩ ⟨book, ph'⟩ rs' (Signer.called (out :: run.outputs)) ∧
      Signed cfg job n ph' run.machine reply addr (rs ++ rs') := by
  induction h generalizing ph rs with
  | released =>
    cases sync with
    | released bottom => exact ⟨_, _, .nil, .released bottom⟩
  | exhausted =>
    cases sync
    exact ⟨_, _, .nil, .exhausted⟩
  | refused => cases sync
  | stopped failed =>
    cases sync
    exact ⟨_, _, .nil, .halted failed⟩
  | @next out x M xs reply addr a answer _ ih =>
    obtain ⟨rfl, _, _, steps, aligned⟩ := advance ok sync answer
    obtain ⟨_, _, rest, last⟩ := ih aligned
    have cons (os) : Signer.called (out :: os) = Signer.called [out] ++ Signer.called os := by
      cases out <;> simp [Signer.called]
    dsimp only
    rw [cons]
    exact ⟨_, _, steps.append rest, last⟩

/-- One signer call of the program, from any loaded branch. The publisher
makes exactly the XMSS calls of these inputs, in order, and reaches the
same branch even when a write was lost. -/
theorem signing_steps (ok : Admitted cfg book job)
    (h : SessionRun cfg.profile (Signer.resume n c) (job.request cfg book) xs reply addr) :
    let run := Signer.run cfg.profile (Signer.resume n c) (.sign (job.request cfg book) :: xs)
    ∃ ph rs, Steps cfg false ⟨book, .ready c⟩ ⟨book, ph⟩ rs (Signer.called run.outputs) ∧
      Signed cfg job n ph run.machine reply addr rs := by
  obtain ⟨_, _, steps, sync⟩ := submit_sign ok n c
  obtain ⟨_, _, rest, last⟩ := dialogue_steps ok sync h
  exact ⟨_, _, steps.append rest, last⟩

end Cylor.Publisher
