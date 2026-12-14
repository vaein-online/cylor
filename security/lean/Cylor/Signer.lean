/-
Cylor v3 §§5–6. The signer for one root, as a machine that its host drives.
An input reports one thing that happened. The output names the one effect
to perform next. Allocation state changes only by steps of the proven
authority, so every run has a journal of authority events.
-/
import Cylor.Publisher
import Cylor.Replies
import Cylor.TraceSigner

namespace Cylor.Signer

open Allocator (Branch Plan Request Call Event State Phase plan certificates initial)
open Publisher (Write)

def shape (p : Wire.Profile) : List Nat := Allocator.profile p.high p.low

/-- The document in flight. The same request continues through every
certificate that its branch still needs. -/
inductive Work where
  | idle
  | reserving (request : Request)
  | reserved (request : Request)
  | calling (request : Request)
  | activating (request : Request)
  deriving DecidableEq, Repr

structure Machine where
  state : State
  work : Work

/-- Key generation. Nothing is reserved and no child is active. -/
def start : Machine := ⟨initial, .idle⟩

/-- A new owner generation that has loaded the stored branch. -/
def resume (generation : Nat) (stored : Branch) : Machine :=
  ⟨⟨generation, .idle stored⟩, .idle⟩

/-- The Boolean in `Write.uncertain` is what storage really did. A host
never learns it. After an uncertain write it stops and later resumes from
a trusted load. -/
inductive Input where
  | sign (request : Request)
  | wrote (outcome : Write)
  | enter
  | returned (record : Bytes)
  | interrupt
  | recover

/-- Only the acknowledged branch write resumes the live machine. The
host never feeds it the hidden persistence bit of an uncertain write. -/
def afterCommit : Host.Ack → Except Host.Reply Input
  | .acknowledged => .ok (.wrote .acknowledged)
  | .uncertain => .error .storageError
  | .fenced => .error .lostOwnership

inductive Output where
  | refused
  | exhausted
  | persist (next : Branch)
  | reserved (address : List Nat)
  | call (q : Call)
  | signature (bytes : Bytes)
  | stopped
  | recovered
  deriving DecidableEq, Repr

/-- Ask storage for the next burn of this document, or report exhaustion. -/
def allocate (ds : List Nat) (n : Nat) (c : Branch) (r : Request) :
    Work × Output × List Event :=
  match plan ds c with
  | none => (.idle, .exhausted, [⟨n, .reserve r⟩])
  | some pl => (.reserving r, .persist pl.burn, [])

/-- The next work, the effect for the host and the authority events that
this input stands for. A reservation becomes an event only when its write
is durable. A call becomes an event when it returns or is lost. -/
def choose (p : Wire.Profile) (M : Machine) (x : Input) : Work × Output × List Event :=
  let ds := shape p
  let n := M.state.epoch
  match x, M.work, M.state.phase with
  | .sign r, .idle, .idle c =>
    if Signing.admissible ⟨n, .reserve r⟩ then allocate ds n c r else (.idle, .refused, [])
  | .wrote w, .reserving r, .idle c =>
    match plan ds c, w with
    | some pl, .acknowledged => (.reserved r, .reserved pl.address, [⟨n, .reserve r⟩])
    | some _, .uncertain true => (.idle, .stopped, [⟨n, .reserve r⟩, ⟨n, .interrupt⟩])
    | _, _ => (.idle, .stopped, [⟨n, .interrupt⟩])
  | .enter, .reserved r, .reserved pl request => (.calling r, .call (pl.call request), [])
  | .returned record, .calling r, .reserved pl _ =>
    if pl.remaining = [] then
      (.idle, .signature (p.toByte :: (pl.parents.flatten ++ record)),
        [⟨n, .invoke record⟩, ⟨n, .finish⟩])
    else (.activating r, .persist (pl.install record), [⟨n, .invoke record⟩])
  | .wrote w, .activating r, .signed pl record =>
    if pl.remaining = [] then (M.work, .refused, []) else
    match w with
    | .acknowledged =>
      let next := allocate ds n (pl.install record) r
      (next.1, next.2.1, ⟨n, .finish⟩ :: next.2.2)
    | .uncertain true => (.idle, .stopped, [⟨n, .finish⟩, ⟨n, .interrupt⟩])
    | .uncertain false => (.idle, .stopped, [⟨n, .interrupt⟩])
  | .interrupt, .calling _, _ => (.idle, .stopped, [⟨n, .invoke []⟩, ⟨n, .interrupt⟩])
  | .interrupt, .idle, _ => (.idle, .stopped, [⟨n, .interrupt⟩])
  | .interrupt, .reserved _, _ => (.idle, .stopped, [⟨n, .interrupt⟩])
  | .recover, .idle, .stopped _ => (.idle, .recovered, [⟨n, .recover⟩])
  | _, work, _ => (work, .refused, [])

structure Result where
  machine : Machine
  output : Output
  events : List Event

/-- The machine never computes a branch itself. It replays the chosen
events on the authority and keeps the state that results. -/
def step (p : Wire.Profile) (M : Machine) (x : Input) : Result :=
  let d := choose p M x
  ⟨⟨(Allocator.run (shape p) M.state d.2.2).1, d.1⟩, d.2.1, d.2.2⟩

theorem step_state (p : Wire.Profile) (M : Machine) (x : Input) :
    (step p M x).machine.state =
      (Allocator.run (shape p) M.state (step p M x).events).1 := rfl

/-- The plan and document of a reservation whose write is still pending.
The host builds everything that the call needs from it before writing. -/
def upcoming (p : Wire.Profile) (M : Machine) : Option (Plan × Request) :=
  match M.work, M.state.phase with
  | .reserving r, .idle c => (plan (shape p) c).map (·, r)
  | _, _ => none

/-- What the host prepared is the call that it is asked to make once the
write is acknowledged. -/
theorem upcoming_call {p : Wire.Profile} {M : Machine} {pl : Plan} {r : Request}
    (h : upcoming p M = some (pl, r)) :
    let R := (step p M (.wrote .acknowledged)).machine
    R.state.phase = .reserved pl r ∧ (step p R .enter).output = .call (pl.call r) := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases work <;> cases phase <;> simp [upcoming] at h
  obtain ⟨_, chosen, rfl, rfl⟩ := h
  simp [step, choose, chosen, Allocator.run, Allocator.step]

structure Run where
  machine : Machine
  outputs : List Output
  journal : List Event

def run (p : Wire.Profile) (M : Machine) : List Input → Run
  | [] => ⟨M, [], []⟩
  | x :: xs =>
    let r := step p M x
    let rest := run p r.machine xs
    ⟨rest.machine, r.output :: rest.outputs, r.events ++ rest.journal⟩

/-- The calls that the host was told to make, in order. -/
def called : List Output → List Call
  | [] => []
  | .call q :: rest => q :: called rest
  | _ :: rest => called rest

/-- A call that was entered and has not returned still counts. The log
needs no record bytes, so an empty placeholder stands for the result. -/
def Machine.unreturned (M : Machine) : List Event :=
  match M.work with
  | .calling _ => [⟨M.state.epoch, .invoke []⟩]
  | _ => []

theorem run_append (ds : List Nat) (s : State) (a b : List Event) :
    Allocator.run ds s (a ++ b) =
      ((Allocator.run ds (Allocator.run ds s a).1 b).1,
        (Allocator.run ds s a).2 ++ (Allocator.run ds (Allocator.run ds s a).1 b).2) := by
  induction a generalizing s with
  | nil => simp [Allocator.run]
  | cons e es ih =>
    rw [List.cons_append]
    simp only [Allocator.run]
    rw [ih]
    cases (Allocator.step ds s e).2 <;> simp [Allocator.record]

theorem journal_state (p : Wire.Profile) (M : Machine) (xs : List Input) :
    (run p M xs).machine.state =
      (Allocator.run (shape p) M.state (run p M xs).journal).1 := by
  induction xs generalizing M with
  | nil => rfl
  | cons x xs ih =>
    simp only [run, run_append]
    exact ih _

private theorem called_cons (o : Output) (os : List Output) :
    called (o :: os) = called [o] ++ called os := by
  cases o <;> simp [called]

/-- Only an invocation can add to the authority's log. -/
private theorem quiet {ds : List Nat} {s : State} {e : Event}
    (h : ∀ r, e.command ≠ .invoke r) (tail : List Call) :
    Allocator.record (Allocator.step ds s e).2 tail = tail := by
  rcases s with ⟨n, phase⟩
  rcases e with ⟨k, cmd⟩
  by_cases stale : k ≠ n
  · simp [Allocator.step, stale, Allocator.record]
  · cases cmd <;> cases phase <;> simp [Allocator.step, stale] at h ⊢ <;>
      (try split) <;> rfl

private theorem invoked (ds : List Nat) (n : Nat) (pl : Plan) (r : Request) (record : Bytes) :
    Allocator.step ds ⟨n, .reserved pl r⟩ ⟨n, .invoke record⟩ =
      (⟨n, .signed pl record⟩, .invoked (pl.call r)) := by
  simp [Allocator.step]

private theorem logged (q : Call) (tail : List Call) :
    Allocator.record (.invoked q) tail = q :: tail := rfl

/-- One step neither adds nor drops a call. What the host is told to
enter is what the authority logs when the call returns or is lost. -/
private theorem step_calls (p : Wire.Profile) (M : Machine) (x : Input) :
    (Allocator.run (shape p) M.state M.unreturned).2 ++ called [(step p M x).output] =
      (Allocator.run (shape p) M.state (step p M x).events).2 ++
        (Allocator.run (shape p) (step p M x).machine.state
          (step p M x).machine.unreturned).2 := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [step, choose, allocate] <;>
    (repeat' split) <;>
    simp [called, Machine.unreturned, Allocator.run, quiet, invoked, logged]

/-- The calls requested from the host are exactly the authority's log of
the journal. This holds from any state and for every input sequence,
including refused inputs, lost writes and interruptions. -/
theorem calls_logged (p : Wire.Profile) (M : Machine) (xs : List Input) :
    (Allocator.run (shape p) M.state M.unreturned).2 ++ called (run p M xs).outputs =
      (Allocator.run (shape p) M.state
        ((run p M xs).journal ++ (run p M xs).machine.unreturned)).2 := by
  induction xs generalizing M with
  | nil => simp [run, called]
  | cons x xs ih =>
    have rest := ih (step p M x).machine
    rw [run_append] at rest
    simp only [run, List.append_assoc, run_append]
    rw [called_cons, ← List.append_assoc, step_calls, List.append_assoc]
    exact congrArg ((Allocator.run (shape p) M.state (step p M x).events).2 ++ ·) rest

def Work.request? : Work → Option Request
  | .idle => none
  | .reserving r | .reserved r | .calling r | .activating r => some r

/-- The document in flight passed the length check when it was accepted. -/
def Admitted (M : Machine) : Prop :=
  ∀ r, M.work.request? = some r → Fits r.context ∧ Fits r.message

private theorem step_admitted {p : Wire.Profile} {M : Machine} (ok : Admitted M) (x : Input) :
    (∀ e ∈ (step p M x).events, Signing.admissible e = true) ∧
      Admitted (step p M x).machine := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [step, choose, allocate] <;>
    (repeat' split) <;>
    simp_all [Admitted, Work.request?, Signing.admissible]

theorem journal_admissible {p : Wire.Profile} {M : Machine} (ok : Admitted M)
    (xs : List Input) :
    ((run p M xs).journal ++ (run p M xs).machine.unreturned).all Signing.admissible = true := by
  induction xs generalizing M with
  | nil =>
    rcases M with ⟨s, work⟩
    cases work <;> simp [run, Machine.unreturned, Signing.admissible]
  | cons x xs ih =>
    have now := step_admitted (p := p) ok x
    have rest := ih now.2
    simp only [run, List.append_assoc, List.all_append, Bool.and_eq_true] at rest ⊢
    exact ⟨List.all_eq_true.mpr now.1, rest⟩

/-- The journal from key generation as a checked trace of the authority. -/
def trace (p : Wire.Profile) (xs : List Input) : Signing.Trace :=
  ⟨(run p start xs).journal ++ (run p start xs).machine.unreturned,
    journal_admissible (by simp [Admitted, start, Work.request?]) xs⟩

/-- The calls requested from the host since key generation are the
authority's calls for the journal. -/
theorem requested (p : Wire.Profile) (xs : List Input) :
    called (run p start xs).outputs = Signing.calls p (trace p xs) := by
  have h := calls_logged p start xs
  rw [show (Allocator.run (shape p) start.state start.unreturned).2 = [] from rfl,
    List.nil_append] at h
  exact h

/-- The signing log of the honest signer proof lists exactly the calls
that the machine requested, each with the input computed from the material. -/
theorem observed (p : Wire.Profile) (m : Signing.Material) (xs : List Input) :
    (called (run p start xs).outputs).map (Signing.prepare p m) =
      Signing.log p m (trace p xs) := by
  rw [requested]
  rfl

/-- A call is requested only from an acknowledged reservation, and
requesting it changes nothing in the authority. -/
theorem call_reserved {p : Wire.Profile} {M : Machine} {x : Input} {q : Call}
    (h : (step p M x).output = .call q) :
    x = .enter ∧ (step p M x).machine.state = M.state ∧
      ∃ pl r, M.state.phase = .reserved pl r ∧ q = pl.call r := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [step, choose, allocate] at h ⊢ <;>
    (repeat' split at h) <;>
    simp_all [Allocator.run]
  exact ⟨_, _, ⟨rfl, rfl⟩, h.symm⟩

/-- The only way into a reserved phase is the acknowledged write of the
burn that the planner chose for the stored branch. -/
theorem reserved_by_ack {p : Wire.Profile} {M : Machine} {x : Input} {pl : Plan} {r : Request}
    (now : (step p M x).machine.state.phase = .reserved pl r)
    (before : ∀ pl r, M.state.phase ≠ .reserved pl r) :
    x = .wrote .acknowledged ∧ M.work = .reserving r ∧
      ∃ c, M.state.phase = .idle c ∧ plan (shape p) c = some pl ∧
        (step p M x).machine.state.phase.stored = pl.burn := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [step, choose, allocate] at now ⊢ <;>
    (repeat' split at now) <;>
    simp_all [Allocator.run, Allocator.step, Phase.stored]

/-- Each outcome of a requested write. An acknowledged or persisted write
leaves the authority holding exactly the branch handed to storage. A write
that did not persist changes nothing. Both uncertain outcomes stop. -/
theorem write_outcomes {p : Wire.Profile} {M : Machine} {x : Input} {b : Branch}
    (asked : (step p M x).output = .persist b) :
    let W := (step p M x).machine
    (step p W (.wrote .acknowledged)).machine.state.phase.stored = b ∧
    (step p W (.wrote (.uncertain true))).machine.state.phase = .stopped b ∧
    (step p W (.wrote (.uncertain false))).machine.state.phase =
      .stopped W.state.phase.stored ∧
    ∀ persisted, (step p W (.wrote (.uncertain persisted))).output = .stopped ∧
      (step p W (.wrote (.uncertain persisted))).machine.work = .idle := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [step, choose, allocate] at asked <;>
    (repeat' split at asked) <;>
    simp_all [step, choose, allocate, Allocator.run, Allocator.step, Phase.stored]
  cases chosen : plan (shape p) b <;> simp [chosen, Allocator.run, Allocator.step]

/-- While stopped the machine requests no effect. Only recovery leaves
this state. A repeated interrupt fences again and keeps the same branch. -/
theorem stopped_waits {p : Wire.Profile} {M : Machine} {c : Branch} (x : Input)
    (stopped : M.state.phase = .stopped c) (idle : M.work = .idle) :
    x = .recover ∨
      (x = .interrupt ∧ (step p M x).output = .stopped ∧
        (step p M x).machine = ⟨⟨M.state.epoch + 1, .stopped c⟩, .idle⟩) ∨
      ((step p M x).machine = M ∧ (step p M x).output = .refused ∧
        (step p M x).events = []) := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  subst stopped idle
  cases x <;> simp [step, choose, Allocator.run, Allocator.step, Phase.stored]

theorem recover_resumes {p : Wire.Profile} {M : Machine} {c : Branch}
    (stopped : M.state.phase = .stopped c) (idle : M.work = .idle) :
    (step p M .recover).machine = resume M.state.epoch c ∧
      (step p M .recover).output = .recovered := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  subst stopped idle
  simp [step, choose, Allocator.run, Allocator.step, resume]

/-- Both continuations of a plan keep the certificates above it verbatim.
Installing a child appends exactly the record that was returned. -/
def Exact (pl : Plan) : Prop :=
  certificates pl.burn = pl.parents ∧
    ∀ record, certificates (pl.install record) = pl.parents ++ [record]

theorem plan_exact {ds : List Nat} {c : Branch} {pl : Plan} (h : plan ds c = some pl) :
    Exact pl ∧ pl.parents <+: certificates c := by
  induction ds generalizing c pl with
  | nil => simp [plan] at h
  | cons b bs ih =>
    have here {i q} (e : Allocator.here b bs i = some q) : Exact q ∧ q.parents = [] := by
      unfold Allocator.here at e
      split at e <;> simp at e
      subst e
      simp [Exact, certificates]
    cases c with
    | next i =>
      obtain ⟨exact, none⟩ := here h
      exact ⟨exact, by simp [none]⟩
    | active i cert child =>
      simp only [plan] at h
      cases e : plan bs child with
      | none =>
        rw [e] at h
        obtain ⟨exact, none⟩ := here h
        exact ⟨exact, by simp [none]⟩
      | some q =>
        rw [e] at h
        obtain ⟨⟨burn, install⟩, pre⟩ := ih e
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨⟨by simp [Allocator.descend, certificates, burn], fun record => by
          simp [Allocator.descend, certificates, install]⟩, ?_⟩
        simpa [Allocator.descend, certificates] using pre

def Held : Phase → Prop
  | .reserved pl _ | .signed pl _ => Exact pl
  | _ => True

private theorem authority_held {ds : List Nat} {s : State} (h : Held s.phase) (e : Event) :
    Held (Allocator.step ds s e).1.phase := by
  rcases s with ⟨n, phase⟩
  rcases e with ⟨k, cmd⟩
  by_cases stale : k ≠ n
  · simpa [Allocator.step, stale] using h
  · cases cmd <;> cases phase <;> simp_all [Allocator.step, Held]
    · rename_i r c
      cases chosen : plan ds c with
      | none => trivial
      | some pl => exact (plan_exact chosen).1
    · rename_i pl record
      by_cases bottom : pl.remaining = [] <;> simp [bottom]

theorem run_held {ds : List Nat} {s : State} (h : Held s.phase) (es : List Event) :
    Held (Allocator.run ds s es).1.phase := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (authority_held h e)

theorem step_held {p : Wire.Profile} {M : Machine} (h : Held M.state.phase) (x : Input) :
    Held (step p M x).machine.state.phase := run_held h _

/-- Every plan reached from key generation has exact continuations. -/
theorem reachable_held (p : Wire.Profile) (xs : List Input) :
    Held (run p start xs).machine.state.phase := by
  rw [journal_state]
  exact run_held (by simp [start, initial, Held]) _

/-- A released signature is the profile byte, the certificates held in
storage at the time of the call, and the returned message record. Its
release leaves the stored branch as the reservation wrote it. -/
theorem signature_stored {p : Wire.Profile} {M : Machine} {x : Input} {bytes : Bytes}
    (held : Held M.state.phase) (h : (step p M x).output = .signature bytes) :
    ∃ record, x = .returned record ∧
      bytes = p.toByte :: ((certificates M.state.phase.stored).flatten ++ record) ∧
      (step p M x).machine.state.phase.stored = M.state.phase.stored := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases x <;> cases work <;> cases phase <;>
    simp only [step, choose, allocate] at h ⊢ <;>
    (repeat' split at h) <;>
    simp_all [Allocator.run, Allocator.step, Phase.stored, Held]
  rw [held.1]
  exact h.symm

/-- The branch written at activation holds the earlier certificates
unchanged, followed by the exact record that the call returned. -/
theorem activation_exact {p : Wire.Profile} {M : Machine} {record : Bytes} {b : Branch}
    (held : Held M.state.phase) (h : (step p M (.returned record)).output = .persist b) :
    certificates b = certificates M.state.phase.stored ++ [record] := by
  rcases M with ⟨⟨n, phase⟩, work⟩
  cases work <;> cases phase <;>
    simp only [step, choose, allocate] at h ⊢ <;>
    (repeat' split at h) <;>
    simp_all [Allocator.run, Allocator.step, Phase.stored, Held]
  rw [← h, held.2, held.1]

end Cylor.Signer
