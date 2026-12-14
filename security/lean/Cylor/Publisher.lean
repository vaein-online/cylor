/-
History revision 2, publication and restart. One serial authority per root.
The storage outcome is an input from the environment, never from a client.
Only the branch and archive persist. An interrupted write has two possible
durable outcomes, indistinguishable to the caller until trusted recovery.
-/
import Cylor.Authority
import Cylor.HistoryFrames
import Cylor.SigningInputs

namespace Cylor.Publisher

open Allocator History

structure Config where
  profile : Wire.Profile
  root : Signing.Fixed 64
  hash : Bytes → Signing.Fixed 64

def Config.shape (cfg : Config) := Allocator.profile cfg.profile.high cfg.profile.low

def Config.domain (cfg : Config) (app : Bytes) : Domain :=
  ⟨cfg.root.val, app, fun x => (cfg.hash x).val⟩

-- ASCII history-init-v2 and history-message-v1.
def initLabel : Bytes := [104, 105, 115, 116, 111, 114, 121, 45, 105, 110, 105, 116, 45, 118, 50]
def legacyLabel : Bytes :=
  [104, 105, 115, 116, 111, 114, 121, 45, 109, 101, 115, 115, 97, 103, 101, 45, 118, 49]

/-- Block even a truncated or malformed frame in either namespace. -/
def reserved (x : Bytes) : Bool :=
  (B marker ++ B legacyLabel).isPrefixOf x || (B marker ++ B messageLabel).isPrefixOf x

def genesis (d : Domain) : Bytes := d.hash (F initLabel [d.root, d.app])

def digest (d : Domain) (k : Nat) (before m : Bytes) : Bytes :=
  d.hash (documentInput d (context d k before) m)

/-- The package and skip entry are stored in parts. No document, key
material or signing continuation is needed to read the exact bytes. -/
structure Row where
  k : Nat
  before : Bytes
  signature : Bytes
  address : List Nat
  digest : Bytes
  commitment : Bytes

def Row.package (r : Row) := be 48 r.k ++ r.before ++ r.signature
def Row.skip (r : Row) := pathEnc r.address ++ r.digest
def Row.pair (r : Row) := (r.package, r.skip)

abbrev Archive := Bytes → List Row

def head (d : Domain) (xs : List Row) : Bytes :=
  match xs.getLast? with
  | some r => r.commitment
  | none => genesis d

def makeRow (d : Domain) (xs : List Row) (m : Bytes) (a : List Nat) (sig : Bytes) : Row :=
  let k := xs.length
  let c := head d xs
  let e := digest d k c m
  ⟨k, c, sig, a, e, d.hash (stepInput d k c ⟨pathEnc a, e⟩)⟩

def insert (book : Archive) (app : Bytes) (r : Row) : Archive :=
  fun other => if other = app then book app ++ [r] else book other

def recover (book : Archive) (app : Bytes) (k : Nat) :=
  (book app)[k]?.map Row.pair

inductive Job where
  | plain (request : Request)
  | publish (app : Bytes) (k : Nat) (document : Bytes)

def Job.request (cfg : Config) (book : Archive) : Job → Request
  | .plain r => r
  | .publish app k m =>
    let d := cfg.domain app
    ⟨context d k (head d (book app)), m⟩

inductive Write where
  | acknowledged
  | uncertain (persisted : Bool)
  deriving Repr

inductive Phase where
  | ready (c : Branch)
  | reserved (p : Plan) (job : Job)
  | signed (p : Plan) (job : Job) (record : Bytes)
  | committed (c : Branch) (app : Bytes) (k : Nat)
  | stopped (c : Branch)

def Phase.stored : Phase → Branch
  | .ready c | .committed c .. | .stopped c => c
  | .reserved p _ | .signed p .. => p.burn

structure State where
  book : Archive
  phase : Phase

def initial : State := ⟨fun _ => [], .ready (.next 0)⟩

inductive Command where
  | submit (job : Job) (reservation : Write)
  | invoke (record : Bytes)
  | finish (write : Write)
  | deliver
  | read (app : Bytes) (k : Nat)
  | interrupt
  | restart

/-- Internal observations include the call made to the signer, never its
withheld result. Only plain, published and recovered carry output bytes. -/
inductive Report where
  | refused
  | conflict
  | exhausted
  | reserved (address : List Nat)
  | invoked (call : Call)
  | activated
  | committed
  | stopped
  | restarted
  | plain (signature : Bytes)
  | published (app : Bytes) (k : Nat) (package : Bytes)
  | recovered (saved : Option (Bytes × Bytes))
  deriving Repr, DecidableEq

abbrev Result := State × Report

def stop (book : Archive) (c : Branch) : Result := (⟨book, .stopped c⟩, .stopped)

def reserve (cfg : Config) (book : Archive) (c : Branch) (job : Job) (w : Write) : Result :=
  match plan cfg.shape c with
  | none => (⟨book, .ready c⟩, .exhausted)
  | some p =>
    match w with
    | .uncertain false => stop book c
    | .uncertain true => stop book p.burn
    | .acknowledged => (⟨book, .reserved p job⟩, .reserved p.address)

/-- Check for an existing record before consulting the allocator. -/
def submit (cfg : Config) (book : Archive) (c : Branch) (job : Job) (w : Write) : Result :=
  let s : State := ⟨book, .ready c⟩
  match job with
  | .plain r =>
    if reserved r.context || !(decide (Fits r.context ∧ Fits r.message)) then (s, .refused)
    else reserve cfg book c job w
  | .publish app k m =>
    let d := cfg.domain app
    match (book app)[k]? with
    | some r =>
      if Fits m ∧ digest d k r.before m = r.digest then
        (s, .published app k r.package)
      else (s, .conflict)
    | none =>
      if k = (book app).length ∧ k < cfg.profile.capacity ∧ Fits app ∧
          Fits (context d k (head d (book app))) ∧ Fits m then
        reserve cfg book c job w
      else (s, .refused)

/-- One atomic append. The acknowledged path remembers only a key for
delivery. Even here the publisher has not returned a package. -/
def commit (book : Archive) (c : Branch) (app : Bytes) (r : Row) (w : Write) : Result :=
  match w with
  | .uncertain false => stop book c
  | .uncertain true => stop (insert book app r) c
  | .acknowledged => (⟨insert book app r, .committed c app r.k⟩, .committed)

/-- A parent activates its exact certificate. Submit again to continue
down the branch. An ordinary v3 message needs no application write. -/
def finish (cfg : Config) (book : Archive) (p : Plan) (job : Job) (record : Bytes)
    (w : Write) : Result :=
  if p.remaining = [] then
    let sig := cfg.profile.toByte :: (p.parents.flatten ++ record)
    match job with
    | .plain _ => (⟨book, .ready p.burn⟩, .plain sig)
    | .publish app _ m =>
      commit book p.burn app (makeRow (cfg.domain app) (book app) m p.address sig) w
  else
    match w with
    | .uncertain false => stop book p.burn
    | .uncertain true => stop book (p.install record)
    | .acknowledged => (⟨book, .ready (p.install record)⟩, .activated)

/-- Inspect the reserved arguments before calling the primitive. This is
an internal signer interface. A stopped publisher has no pending call. -/
def pending (cfg : Config) (s : State) : Option Call :=
  match s.phase with
  | .reserved p job => some (p.call (job.request cfg s.book))
  | _ => none

def step (cfg : Config) (s : State) (cmd : Command) : Result :=
  match cmd, s.phase with
  | .interrupt, ph => stop s.book ph.stored
  | .restart, .stopped c => (⟨s.book, .ready c⟩, .restarted)
  | .read app k, .ready _ => (s, .recovered (recover s.book app k))
  | .submit job w, .ready c => submit cfg s.book c job w
  | .invoke record, .reserved p job =>
    (⟨s.book, .signed p job record⟩, .invoked (p.call (job.request cfg s.book)))
  | .finish w, .signed p job record => finish cfg s.book p job record w
  | .deliver, .committed c app k =>
    match (s.book app)[k]? with
    | some r => (⟨s.book, .ready c⟩, .published app k r.package)
    | none => stop s.book c
  | _, _ => (s, .refused)

def run (cfg : Config) (s : State) (cmds : List Command) :=
  cmds.foldl (fun t cmd => (step cfg t cmd).1) s

theorem reserved_plain (cfg book c label tail m w)
    (h : label = legacyLabel ∨ label = messageLabel) :
    let s : State := ⟨book, .ready c⟩
    step cfg s (.submit (.plain ⟨B marker ++ B label ++ tail, m⟩) w) = (s, .refused) := by
  have blocked : reserved (B marker ++ B label ++ tail) := by
    rw [reserved, Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
    rcases h with rfl | rfl
    · exact .inl (List.prefix_append ..)
    · exact .inr (List.prefix_append ..)
  simp only [step, submit, blocked, Bool.true_or, if_true]

theorem reservation_outcomes (cfg book c job p) (chosen : plan cfg.shape c = some p) :
    reserve cfg book c job (.uncertain false) = stop book c ∧
    reserve cfg book c job (.uncertain true) = stop book p.burn ∧
    reserve cfg book c job .acknowledged =
      (⟨book, .reserved p job⟩, .reserved p.address) := by
  simp [reserve, chosen]

theorem stopped_until_restart (cfg book c cmd) (h : cmd ≠ Command.restart) :
    (step cfg ⟨book, .stopped c⟩ cmd).1 = ⟨book, .stopped c⟩ ∧
    ((step cfg ⟨book, .stopped c⟩ cmd).2 = .refused ∨
     (step cfg ⟨book, .stopped c⟩ cmd).2 = .stopped) := by
  cases cmd <;> simp_all [step, stop, Phase.stored]

theorem pending_iff (cfg s record call) :
    pending cfg s = some call ↔ (step cfg s (.invoke record)).2 = .invoked call := by
  cases h : s.phase <;> simp [pending, step, h]

theorem invoke_withheld (cfg book p job record) :
    step cfg ⟨book, .reserved p job⟩ (.invoke record) =
      (⟨book, .signed p job record⟩, .invoked (p.call (job.request cfg book))) := rfl

theorem interrupted (cfg book p job record) :
    step cfg ⟨book, .signed p job record⟩ .interrupt = stop book p.burn ∧
    step cfg ⟨book, .reserved p job⟩ .interrupt = stop book p.burn := ⟨rfl, rfl⟩

/-- The same stopped response for either history write outcome. Only an
acknowledged commit can proceed straight to delivery. -/
theorem atomic_commit (cfg book p app k m record) (bottom : p.remaining = []) :
    let s : State := ⟨book, .signed p (.publish app k m) record⟩
    let sig := cfg.profile.toByte :: (p.parents.flatten ++ record)
    let r := makeRow (cfg.domain app) (book app) m p.address sig
    let next := insert book app r
    step cfg s (.finish (.uncertain false)) = stop book p.burn ∧
    step cfg s (.finish (.uncertain true)) = stop next p.burn ∧
    step cfg s (.finish .acknowledged) =
      (⟨next, .committed p.burn app r.k⟩, .committed) := by
  simp [step, finish, bottom, commit]

theorem exact_delivery (cfg book c app r) (next : r.k = (book app).length) :
    let saved := insert book app r
    step cfg ⟨saved, .committed c app r.k⟩ .deliver =
      (⟨saved, .ready c⟩, .published app r.k r.package) ∧
    recover saved app r.k = some r.pair := by
  have atKey : (insert book app r app)[r.k]? = some r := by
    simp [insert, next, List.getElem?_concat_length]
  simp [step, atKey, recover]

/-- No reservation or invocation, regardless of exhaustion or of the
write outcome supplied for an unused reservation. -/
theorem retry (cfg : Config) (book : Archive) (c app k m w) {r}
    (saved : (book app)[k]? = some r) :
    let s : State := ⟨book, .ready c⟩
    step cfg s (.submit (.publish app k m) w) =
      (s, if Fits m ∧ digest (cfg.domain app) k r.before m = r.digest then
        .published app k r.package else .conflict) := by
  simp only [step, submit, saved]
  split <;> rfl

theorem recover_exact (cfg : Config) (book : Archive) (c app k) {r}
    (saved : (book app)[k]? = some r) :
    let s : State := ⟨book, .ready c⟩
    step cfg s (.read app k) = (s, .recovered (some r.pair)) := by
  simp [step, recover, saved]

end Cylor.Publisher
