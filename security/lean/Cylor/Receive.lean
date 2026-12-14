/-
The reader's rules with its two local checks run in a monad, so that the
native reader can hash through a fallible provider. The rules themselves
are copied branch for branch from `Reader`.
Result: with deterministic checks each function here is the proven one.
-/
import Cylor.Packages

namespace Cylor.Reader

open Wire

variable {m : Type → Type} [Monad m]

/-- The reader's two local checks: authenticate one record, and walk one
bridge from a head to an authenticated endpoint. The bridge is a byte
array, read in place. -/
structure Checks (m : Type → Type) where
  endpoint : Record → m (Option Endpoint)
  bridge : Head → Endpoint → ByteArray → m BridgeCheck

def Config.checks (cfg : Config) : Checks Id :=
  ⟨cfg.verify, fun h e input => cfg.checkBridge h e (ofArray input)⟩

/-- What arrives with a record. The bridge stays the byte array that the
caller holds, so that the walk needs no copy of it. -/
structure Delivery where
  bridge : Option ByteArray := none
  adopt : Bool := false
  requireFull : Bool := false

/-- The same delivery as the options of the proven reader. -/
def Delivery.options (d : Delivery) : Options := ⟨d.bridge.map ofArray, d.adopt, d.requireFull⟩

/-- The fields of a configuration that are plain data. The native reader
passes its checks separately, and the two functions here are never called. -/
def frame (scope : Scope) (genesis : Bytes) : Config :=
  ⟨scope, genesis, fun _ => none, fun _ _ _ => .malformed⟩

def inspectM (cfg : Config) (checks : Checks m) (r : Record) : m (Except Rejection Entry) := do
  match ← checks.endpoint r with
  | none => return .error .invalid
  | some e =>
    if e.k = 0 ∧ e.before ≠ cfg.genesis then return .error .invalid
    else if e.k > e.ordinal then return .error .impossible
    else return .ok ⟨r, e⟩

/-- A bridge that reproduced the signed commitment out of order. Its bytes
are copied only when there is an earlier record to hold them against. -/
def unordered (c : Checkpoint) (e : Entry) (input : ByteArray) : Decision :=
  match c.kept with
  | [] => .reject .impossible
  | past :: _ => .conflict ⟨past.record, e.record, some (ofArray input)⟩

/-- The bridge is walked only on the last branch, after both signed
endpoints have passed every test that needs no bridge. -/
def forwardM (cfg : Config) (checks : Checks m) (c : Checkpoint) (e : Entry)
    (bridge : Option ByteArray) : m Decision :=
  let h := head cfg c
  let x := e.endpoint
  if h.count = 0 ∧ x.k > 0 ∧ bridge.isNone then pure (.reject .authentic)
  else if x.ordinal < h.nextOrdinal + (x.k - h.count) then pure (contradiction c e none)
  else if x.k = h.count then
    if x.before ≠ h.commitment then pure (contradiction c e none)
    else if (bridge.getD .empty).isEmpty then pure (.accept .linked e)
    else pure (.reject .badBridge)
  else match bridge with
    | none => pure (.reject .gap)
    | some input => do
      match ← checks.bridge h x input with
      | .malformed => pure (.reject .badBridge)
      | .mismatch => pure (.reject .gap)
      | .unordered => pure (unordered c e input)
      | .verified => pure (.accept .bridged e)

def proposeM (cfg : Config) (checks : Checks m) (c : Checkpoint) (e : Entry) (d : Delivery) :
    m Decision :=
  if d.adopt then
    if (head cfg c).count = 0 ∧ e.endpoint.k > 0 ∧ d.bridge.isNone then
      pure (.accept .adopted e)
    else pure (.reject .adoptionError)
  else if e.endpoint.k < (head cfg c).count then pure (compareOld c e)
  else forwardM cfg checks c e d.bridge

def assessM (cfg : Config) (checks : Checks m) (c : Checkpoint) (r : Record) (d : Delivery) :
    m Decision := do
  match ← inspectM cfg checks r with
  | .error reason => return .reject reason
  | .ok e =>
    return requireFull cfg c { requireFull := d.requireFull } (← proposeM cfg checks c e d)

/-- One record. The new checkpoint differs from the old one only when the
decision is an acceptance. -/
def receiveM (cfg : Config) (checks : Checks m) (c : Checkpoint) (r : Record)
    (d : Delivery := {}) : m (Checkpoint × Decision) := do
  let out ← assessM cfg checks c r d
  return (update cfg c out, out)

/-- A loop, so that a long archive needs no deep stack. `done` holds the
entries so far, newest last. -/
def restoreM (cfg : Config) (checks : Checks m) :
    List Record → List Entry → m (Option (List Entry))
  | [], done => pure (some done.reverse)
  | r :: rest, done => do
    match ← inspectM cfg checks r with
    | .error _ => return none
    | .ok e => restoreM cfg checks rest (e :: done)

/-- Restart. Every kept record is authenticated again under the pinned
scope before its endpoint is trusted. -/
def reopenM (cfg : Config) (checks : Checks m) (s : Stored) : m (Option Checkpoint) := do
  if s.scope ≠ cfg.scope then return none
  return (← restoreM cfg checks s.records []).map fun kept => ⟨s.toCoverage, kept⟩

/-! With deterministic checks these are the proven rules. -/

private theorem empty_iff (x : ByteArray) : x.isEmpty = true ↔ ofArray x = [] := by
  cases x
  simp [ByteArray.isEmpty, ByteArray.size, ofArray]

theorem inspectM_eq (cfg : Config) (r : Record) :
    inspectM cfg cfg.checks r = inspect cfg r := by
  simp only [inspectM, inspect, Config.checks, bind, pure]
  cases cfg.verify r <;> rfl

theorem unordered_eq (c : Checkpoint) (e : Entry) (input : ByteArray) :
    unordered c e input = contradiction c e (some (ofArray input)) := by
  unfold unordered contradiction
  cases c.kept <;> rfl

theorem forwardM_eq (cfg : Config) (c : Checkpoint) (e : Entry) (bridge : Option ByteArray) :
    forwardM cfg cfg.checks c e bridge = forward cfg c e (bridge.map ofArray) := by
  cases bridge with
  | none =>
    have empty : ByteArray.empty.isEmpty = true := rfl
    simp [forwardM, forward, Config.checks, pure, empty]
  | some input =>
    simp only [forwardM, forward, Config.checks, bind, pure, Option.isNone_some, Option.map_some',
      Option.getD_some, Bool.false_eq_true, and_false, reduceCtorEq, unordered_eq]
    by_cases empty : input.isEmpty = true
    · simp only [empty, (empty_iff input).mp empty, if_true]
      rfl
    · have full : ofArray input ≠ [] := fun h => empty ((empty_iff input).mpr h)
      simp only [empty, full, if_false]
      rfl

theorem proposeM_eq (cfg : Config) (c : Checkpoint) (e : Entry) (d : Delivery) :
    proposeM cfg cfg.checks c e d = propose cfg c e d.options := by
  rcases d with ⟨bridge, adopt, full⟩
  simp only [proposeM, propose, forwardM_eq, Delivery.options, pure]
  cases bridge <;> simp

theorem assessM_eq (cfg : Config) (c : Checkpoint) (r : Record) (d : Delivery) :
    assessM cfg cfg.checks c r d = assess cfg c r d.options := by
  simp only [assessM, assess, inspectM_eq, proposeM_eq, bind, pure]
  cases inspect cfg r with
  | error => rfl
  | ok e => cases propose cfg c e d.options <;> rfl

/-- **The native reader decides as the proven reader does.** -/
theorem receiveM_eq (cfg : Config) (c : Checkpoint) (r : Record) (d : Delivery) :
    receiveM cfg cfg.checks c r d = receive cfg c r d.options := by
  simp only [receiveM, receive, assessM_eq, bind, pure]

private theorem restoreM_eq (cfg : Config) (records : List Record) (done : List Entry) :
    restoreM cfg cfg.checks records done =
      (records.mapM (fun r => (inspect cfg r).toOption)).map (done.reverse ++ ·) := by
  induction records generalizing done with
  | nil => simp [restoreM, pure]
  | cons r rest ih =>
    simp only [restoreM, inspectM_eq, List.mapM_cons, bind, pure]
    cases inspect cfg r with
    | error => rfl
    | ok e =>
      show restoreM cfg cfg.checks rest (e :: done) = _
      rw [ih]
      cases rest.mapM (fun r => (inspect cfg r).toOption) <;>
        simp [Except.toOption, Option.bind]

theorem reopenM_eq (cfg : Config) (s : Stored) :
    reopenM cfg cfg.checks s = reopen cfg s := by
  simp only [reopenM, reopen, restoreM_eq, bind, pure]
  by_cases same : s.scope = cfg.scope
  · simp only [same, ne_eq, not_true_eq_false, if_false, guard, if_true]
    cases s.records.mapM (fun r => (inspect cfg r).toOption) <;> rfl
  · simp [same, guard]
    rfl

/-- The plain data of a configuration decides everything outside the two
checks. So the native reader may carry `frame` in place of the full one. -/
theorem receiveM_frame (cfg : Config) (checks : Checks m) (c : Checkpoint) (r : Record)
    (d : Delivery) :
    receiveM (frame cfg.scope cfg.genesis) checks c r d = receiveM cfg checks c r d := rfl

theorem reopenM_frame (cfg : Config) (checks : Checks m) (s : Stored) :
    reopenM (frame cfg.scope cfg.genesis) checks s = reopenM cfg checks s := by
  have restore : ∀ records done,
      restoreM (frame cfg.scope cfg.genesis) checks records done =
        restoreM cfg checks records done := by
    intro records
    induction records with
    | nil => intro done; rfl
    | cons r rest ih =>
      intro done
      simp only [restoreM, ih]
      rfl
  simp only [reopenM, restore]
  rfl

end Cylor.Reader

namespace Cylor.History

open Wire

variable {m : Type → Type} [Monad m]

/-- The checks of revision 2 for one verifier. The bridge walk reads the
array in place and hashes one step per entry. -/
def checks (v : Verifier m) : Reader.Checks m where
  endpoint := endpoint v
  bridge h e input := classify e <$> scan v.profile v.domain h (e.k - h.count) input

theorem checks_eq (v : Verifier Id) (key : Bytes) (archive : Bool) :
    checks v = (packageReader v key archive).checks := by
  simp only [checks, Reader.Config.checks, packageReader]
  congr 1
  funext h e input
  exact (checkBridge_eq v.profile v.domain h e input).symm

/-- The genesis commitment that the native reader computes at start. -/
theorem initialHead_genesis (d : Domain) : (initialHead d).commitment = Publisher.genesis d := rfl

/-- **One record through the native reader.** For deterministic hashes
the reader that runs on real bytes is `Reader.receive` on the reader of
`Packages`, to which every theorem about accepted histories applies. -/
theorem receive_eq (v : Verifier Id) (key : Bytes) (archive : Bool) (c : Reader.Checkpoint)
    (r : Reader.Record) (d : Reader.Delivery) :
    Reader.receiveM (Reader.frame ⟨key, v.domain.app, archive⟩ (Publisher.genesis v.domain))
        (checks v) c r d =
      Reader.receive (packageReader v key archive) c r d.options := by
  rw [checks_eq v key archive, ← Reader.receiveM_eq]
  exact Reader.receiveM_frame (packageReader v key archive) _ c r d

/-- **Restart of the native reader.** -/
theorem reopen_eq (v : Verifier Id) (key : Bytes) (archive : Bool) (s : Reader.Stored) :
    Reader.reopenM (Reader.frame ⟨key, v.domain.app, archive⟩ (Publisher.genesis v.domain))
        (checks v) s =
      Reader.reopen (packageReader v key archive) s := by
  rw [checks_eq v key archive, ← Reader.reopenM_eq]
  exact Reader.reopenM_frame (packageReader v key archive) _ s

end Cylor.History
