/-
Protected backend contract for one root and one provisioned reader.
Events include private service boundaries and environmental outcomes.
They are not a client API. In particular only the supervisor can establish
recovery facts, and only the trusted verifier supplies reader decisions.
-/
import Cylor.Publisher
import Cylor.Reader

namespace Cylor.Backend

open Publisher

structure Owner where
  principal : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure ReaderKey where
  reader : Nat
  root : Bytes
  app : Bytes
  revision : Nat
  archive : Bool
  deriving DecidableEq, Repr

structure Config where
  signer : Publisher.Config
  reader : Nat
  app : Bytes
  archive : Bool

def Config.key (cfg : Config) : ReaderKey :=
  ⟨cfg.reader, cfg.signer.root.val, cfg.app, 2, cfg.archive⟩

structure Signed where
  k : Nat
  ordinal : Nat
  commitment : Bytes
  record : Reader.Record
  deriving DecidableEq, Repr

structure Conflict where
  first : Signed
  second : Signed
  bridge : Option Reader.Payload
  deriving DecidableEq, Repr

structure Checkpoint where
  version : Nat
  count : Nat
  commitment : Bytes
  lastOrdinal : Option Nat
  adopted : Option Nat
  gaps : List (Nat × Nat)
  retained : List Signed
  conflicts : List Conflict
  deriving DecidableEq, Repr

def Checkpoint.verifiedPrefix (c : Checkpoint) :=
  if c.adopted.isSome then 0 else (c.gaps.head?.map Prod.fst).getD c.count

inductive Advance where
  | linked
  | bridged
  | adopted
  deriving DecidableEq, Repr

/-- A verified change relative to the pinned reader and expected version.
Other verifier verdicts perform no storage operation. -/
inductive Change where
  | accept (kind : Advance) (record : Signed) (requireFull : Bool)
  | conflict (evidence : Conflict)

def update (cfg : Config) (c : Checkpoint) : Change → Option Checkpoint
  | .conflict proof =>
    some { c with version := c.version + 1, conflicts := proof :: c.conflicts }
  | .accept kind r full =>
    let first := (c.lastOrdinal.map Nat.succ).getD 0
    let valid : Bool := match kind with
      | .linked => r.k == c.count
      | .bridged => c.count < r.k
      | .adopted => c.count == 0 && 0 < r.k
    if !valid || r.k > r.ordinal || r.ordinal ≥ cfg.signer.profile.capacity ||
        first + (r.k - c.count) > r.ordinal ||
        (full && (kind != .linked || c.verifiedPrefix != c.count)) then none
    else some { c with
      version := c.version + 1
      count := r.k + 1
      commitment := r.commitment
      lastOrdinal := some r.ordinal
      adopted := if kind == .adopted then some r.k else c.adopted
      gaps := if kind == .bridged then c.gaps ++ [(c.count, r.k)] else c.gaps
      retained := if cfg.archive then r :: c.retained else [r] }

structure State where
  owner : Owner
  publisher : Publisher.State
  checkpoint : Checkpoint
  calling : Bool := false
  retired : Bool := false

/-- Explicit provisioning only. Recovery never calls this function. -/
def initial (cfg : Config) (principal : Nat) : State :=
  { owner := ⟨principal, 0⟩
    publisher := Publisher.initial
    checkpoint := ⟨0, 0, genesis (cfg.signer.domain cfg.app), none, none, [], [], []⟩ }

inductive Action where
  | submit (job : Job) (reservation : Write)
  | enter
  | returned (record : Bytes)
  | finish (write : Write)
  | deliver
  | read (app : Bytes) (k : Nat)
  | load (key : ReaderKey)
  | save (key : ReaderKey) (expected : Nat) (change : Change) (write : Write)

structure Evidence where
  signerFenced : Bool
  primaryExclusive : Bool
  identityMatches : Bool
  latest : Bool

inductive Event where
  | request (actor : Owner) (action : Action)
  | handoff (expected : Owner) (principal : Nat) (write : Write)
  | interrupt
  | recover (evidence : Evidence) (write : Write)
  | retire

inductive Report where
  | publisher (report : Publisher.Report)
  | withheld
  | loaded (checkpoint : Checkpoint)
  | saved (version : Nat)
  | staleVersion
  | owner (current : Owner)
  | busy
  | retired
  deriving DecidableEq, Repr

abbrev Result := State × Report

private def refuse (s : State) : Result := (s, .publisher .refused)

private def stop (s : State) : Result :=
  ({ s with calling := false, publisher := ⟨s.publisher.book, .stopped s.publisher.phase.stored⟩ },
    .publisher .stopped)

/-- No acknowledgement is leaked by either ambiguous outcome. -/
private def write (old new : State) (ok : Report) : Write → Result
  | .acknowledged => (new, ok)
  | .uncertain persisted => stop (if persisted then new else old)

private def save (cfg : Config) (s : State) (key : ReaderKey) (expected : Nat)
    (change : Change) (w : Write) : Result :=
  if key ≠ cfg.key then refuse s
  else if expected ≠ s.checkpoint.version then (s, .staleVersion)
  else match update cfg s.checkpoint change with
    | none => refuse s
    | some c => write s { s with checkpoint := c } (.saved c.version) w

private def publish (cfg : Config) (s : State) (cmd : Command) : Result :=
  let (p, out) := Publisher.step cfg.signer s.publisher cmd
  ({ s with publisher := p }, .publisher out)

/-- Entry consumes the one permission before the primitive starts. The
publisher's combined invocation is split here so a call can be suspended
or lost before its opaque result exists. -/
private def request (cfg : Config) (s : State) (action : Action) : Result :=
  match action with
  | .enter =>
    if s.calling then refuse s
    else match pending cfg.signer s.publisher with
      | none => refuse s
      | some call => ({ s with calling := true }, .publisher (.invoked call))
  | .returned record =>
    if s.calling then
      let (p, _) := Publisher.step cfg.signer s.publisher (.invoke record)
      ({ s with calling := false, publisher := p }, .withheld)
    else refuse s
  | .finish w => publish cfg s (.finish w)
  | .deliver => publish cfg s .deliver
  | .submit job w => publish cfg s (.submit job w)
  | .read app k => publish cfg s (.read app k)
  | .load key => match s.publisher.phase with
    | .ready _ => if key = cfg.key then (s, .loaded s.checkpoint) else refuse s
    | _ => refuse s
  | .save key v change w => match s.publisher.phase with
    | .ready _ => save cfg s key v change w
    | _ => refuse s

private def rotate (s : State) (principal : Nat) (w : Write) : Result :=
  let owner : Owner := ⟨principal, s.owner.generation + 1⟩
  let ready : Publisher.State := ⟨s.publisher.book, .ready s.publisher.phase.stored⟩
  write s { s with owner, publisher := ready, calling := false } (.owner owner) w

def step (cfg : Config) (s : State) (e : Event) : Result :=
  if s.retired then (s, .retired)
  else match e with
    | .interrupt => stop s
    | .retire => let t := (stop s).1; ({ t with retired := true }, .retired)
    | .recover facts w =>
      match s.publisher.phase with
      | .stopped _ =>
        if facts.signerFenced && facts.primaryExclusive && facts.identityMatches && facts.latest
        then rotate s s.owner.principal w
        else stop s
      | _ => refuse s
    | .handoff expected principal w =>
      if expected ≠ s.owner then refuse s
      else match s.publisher.phase with
        | .ready _ => rotate s principal w
        | .stopped _ => refuse s
        | _ => (s, .busy)
    | .request actor action =>
      if actor ≠ s.owner then refuse s else request cfg s action

theorem stale_refused (cfg s actor action) (live : s.retired = false)
    (stale : actor ≠ s.owner) :
    step cfg s (.request actor action) = (s, .publisher .refused) := by
  simp [step, live, stale, refuse]

theorem entry_authorized (cfg s actor t call)
    (entered : step cfg s (.request actor .enter) = (t, .publisher (.invoked call))) :
    actor = s.owner ∧ s.retired = false ∧ s.calling = false ∧
    pending cfg.signer s.publisher = some call ∧
    t = { s with calling := true } := by
  simp only [step, request] at entered
  split at entered <;> simp_all [refuse]
  split at entered <;> simp_all [refuse]
  split at entered <;> simp_all [refuse]
  split at entered <;> simp_all [refuse]

theorem stopped_refused (cfg s actor action c) (live : s.retired = false)
    (idle : s.calling = false) (halt : s.publisher.phase = .stopped c) :
    step cfg s (.request actor action) = (s, .publisher .refused) := by
  cases s
  simp only at live idle halt
  subst_vars
  cases action <;> simp [step, request, halt, refuse, publish,
    Publisher.step, pending]

theorem retired_terminal (cfg s e) (h : s.retired = true) :
    step cfg s e = (s, .retired) := by simp [step, h]

end Cylor.Backend
