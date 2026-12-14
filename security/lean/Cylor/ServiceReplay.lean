/-
One gated service request. Lift the native publisher's effect semantics
to Backend.step, preserving the owner, checkpoint, durable state, client
replies and XMSS entries. No restart is available inside the request.
-/
import Cylor.Backend
import Cylor.PublisherReplay

namespace Cylor.Service

open Publisher
open Backend (Owner Checkpoint)
open Allocator (Call)

/-- Between publisher commands the service still holds the gate. Only
between starting XMSS and its return does the backend set 'calling'. -/
def held (owner : Owner) (reader : Checkpoint) (p : State) : Backend.State :=
  ⟨owner, p, reader, false, false⟩

def releases : Backend.Report → List Report
  | .publisher r => visible r
  | _ => []

def entries : Backend.Report → List Call
  | .publisher r => entered r
  | _ => []

/-- A publisher path cannot hide a reader operation behind an unchanged
state and empty lists of releases and calls. -/
def publisherAction : Backend.Action → Bool
  | .submit .. | .enter | .returned _ | .finish _ | .deliver | .read .. => true
  | .load _ | .save .. => false

/-- A sequence of publisher steps under one owner. Neither reader nor
supervisor commands can enter, even at a ready phase between burns. -/
inductive Path (cfg : Backend.Config) (owner : Owner) :
    Backend.State → Backend.State → List Report → List Call → Prop where
  | nil : Path cfg owner s s [] []
  | request {a : Backend.Action}
      (first : Backend.step cfg s (.request owner a) = (u, r))
      (rest : Path cfg owner u t rs qs)
      (allowed : publisherAction a = true := by rfl) :
      Path cfg owner s t (releases r ++ rs) (entries r ++ qs)
  | interrupt (first : Backend.step cfg s .interrupt = (u, .publisher .stopped))
      (rest : Path cfg owner u t rs qs) : Path cfg owner s t rs qs

variable {cfg : Backend.Config} {owner : Owner} {reader : Checkpoint}
  {s t u : State} {r : Report} {rs : List Report} {qs : List Call}

/-- These commands use the native publisher directly. -/
private theorem forward (a : Backend.Action) (cmd : Command) (allowed : publisherAction a = true)
    (same : ∀ p, Backend.step cfg (held owner reader p) (.request owner a) =
      (held owner reader (step cfg.signer p cmd).1, .publisher (step cfg.signer p cmd).2))
    (first : step cfg.signer s cmd = (u, r))
    (rest : Path cfg owner (held owner reader u) (held owner reader t) rs qs) :
    Path cfg owner (held owner reader s) (held owner reader t)
      (visible r ++ rs) (entered r ++ qs) := by
  have h := same s
  rw [first] at h
  exact .request h rest allowed

private theorem invoke (record : Bytes)
    (first : step cfg.signer s (.invoke record) = (u, r))
    (rest : Path cfg owner (held owner reader u) (held owner reader t) rs qs) :
    Path cfg owner (held owner reader s) (held owner reader t)
      (visible r ++ rs) (entered r ++ qs) := by
  rcases s with ⟨book, ph⟩
  cases ph <;> simp [step] at first <;> obtain ⟨rfl, rfl⟩ := first
  case reserved.intro pl job =>
    let start := held owner reader ⟨book, .reserved pl job⟩
    have enter : Backend.step cfg start (.request owner .enter) =
        ({ start with calling := true }, .publisher (.invoked (pl.call (job.request cfg.signer book)))) := by
      simp [Backend.step, start, held]; rfl
    have back : Backend.step cfg { start with calling := true } (.request owner (.returned record)) =
        (held owner reader ⟨book, .signed pl job record⟩, .withheld) := by
      simp [Backend.step, start, held]; rfl
    exact .request enter (.request back rest)
  all_goals
    refine Path.request (a := .enter) (r := .publisher .refused) ?_ rest
    simp [Backend.step, held]; rfl

/-- Lift each publisher command, splitting invoke into entry and private
return. The service cannot silently recover or change owners. -/
theorem liftRequest (h : Steps cfg.signer false s t rs qs) (owner reader) :
    Path cfg owner (held owner reader s) (held owner reader t) rs qs := by
  induction h with
  | nil => exact .nil
  | @cons s u r t rs qs cmd first _ allowed ih =>
    cases cmd with
    | restart => contradiction
    | interrupt =>
      simp [step, Publisher.stop] at first
      obtain ⟨rfl, rfl⟩ := first
      exact .interrupt rfl ih
    | invoke record => exact invoke record first ih
    | submit job w => exact forward (.submit job w) _ rfl (by intro; simp [Backend.step, held]; rfl) first ih
    | finish w => exact forward (.finish w) _ rfl (by intro; simp [Backend.step, held]; rfl) first ih
    | deliver => exact forward .deliver _ rfl (by intro; simp [Backend.step, held]; rfl) first ih
    | read app k => exact forward (.read app k) _ rfl (by intro; simp [Backend.step, held]; rfl) first ih

/-- Every execution of Program.plain, publish or recover at the service
ports, from any loaded branch and ledger. This is the path of this
session alone. If fenced it closes without another write. Its final
view is not the snapshot from which another owner recovers. The check
of the signed address need not succeed. -/
theorem request_path (owner : Owner) (reader : Checkpoint)
    (h : RequestRun cfg.signer check book (Signer.resume owner.generation c) es rs closed) :
    let signer := Signer.run cfg.signer.profile (Signer.resume owner.generation c) (inputs es)
    let last := signer.machine.state.phase.stored
    Path cfg owner (held owner reader ⟨book, .ready c⟩)
      (held owner reader ⟨stored book es, if closed then .stopped last else .ready last⟩)
      rs (Signer.called signer.outputs) := by
  obtain ⟨⟨steps, _⟩, rfl⟩ := request_steps h
  exact liftRequest steps owner reader

end Cylor.Service
