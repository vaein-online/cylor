/-
The backend contract suite on the real service and a PostgreSQL 17
primary, with disposable keys.

  checkPostgres SIGNER-CONNINFO ADMIN-CONNINFO DIR

What is real: the service code, its transactions, the signer machine, the
XMSS calls and every reply that ends a request. What the test controls is
where a request waits and what happens to one COMMIT.

- A request runs on its own thread and is held at four boundaries inside
  the service. A contract event lets it run to the next one. An interrupt
  makes the held request fail there.
- The contract names those boundaries as events and expects a report for
  each. The service has no request for them, so this driver writes these
  reports itself, from where the held request stands: `reserved`,
  `invoked`, `activated` and `committed` when it arrives at a boundary,
  `withheld` when the suite names the result that XMSS returned, and
  `refused` when an idle owner sends a boundary event with no request
  held. Every other report is the service's own answer.
- An uncertain write is made at the session: the server ends the session
  before COMMIT, or the COMMIT is answered and the answer is discarded.
- XMSS entries are seen at the hash provider, apart from the signer
  machine: a message hash whose randomizer is the output of the hash call
  just before it. Each entry must be the call that the machine asked for,
  on a leaf never used before, at an address that the database already
  showed as spent when the entry began.
- Reader changes in the suite are synthetic verified decisions, given at
  the storage boundary. The reference reader runs on real records in a
  check of its own below.
- The suite's expected values come from SHA3-512 and from the framing
  code that the service uses too. The independent check is the file
  `DIR/released`: every signature and package that a request released,
  for the Python model to verify with its own code.
-/
import ServiceIO
import BackendTests

open Cylor Cylor.Crypto Cylor.Wire Cylor.Host Cylor.Service Cylor.Postgres
open Cylor.Backend BackendTests
open Cylor.Publisher (Write Job)
open Cylor.HistoryIO (requireSome)
open Allocator (Branch Call)

private def fail (message : String) : IO α := throw <| IO.userError s!"postgres check: {message}"

private def note (text : String) : Bytes := ofArray text.toUTF8

/-- Where a request can be held. Each is a boundary inside the service. -/
private inductive Stage where
  /-- The burn is committed and acknowledged. XMSS has not been entered. -/
  | reserved (address : List Nat)
  /-- XMSS returned. Nothing is written or released. -/
  | returned (record : Bytes)
  /-- The child slot is installed. The next burn has not been asked. -/
  | activated
  /-- The record is committed. Its package is not released. -/
  | committed

private inductive Answer where
  | plain (out : Outcome Reply)
  | published (app : Bytes) (k : Nat) (out : Outcome Published)

private inductive Stop where
  | parked (stage : Stage)
  | finished (answer : Except IO.Error Answer)

private instance : Nonempty Stop := ⟨.parked .activated⟩

private inductive Order where
  | proceed
  | abort
  deriving Inhabited

/-- The request that is held. -/
private structure Flight where
  owner : Owner
  job : Job
  stage : Stage
  /-- The suite has taken the result at the return barrier. -/
  taken : Bool

/-- One failure of the hash provider, at a chosen place. -/
private inductive Fault where
  /-- The first PRF call, which inside XMSS computes the randomizer. -/
  | randomizer
  /-- The checksum of the next image of `DIR/mark`. -/
  | mark
  /-- The checksum of the next identity image, which retirement writes. -/
  | identity
  /-- The digest of the next token: 32 bytes, when a request is admitted. -/
  | admission
  deriving DecidableEq

/-- One XMSS signing entry as the hash provider saw it. -/
private structure Seen where
  root : Bytes
  leaf : Bytes
  input : Bytes
  /-- The branch in the database when the entry began. -/
  durable : Option Branch

/-- What the service's hooks share with the suite. The suite's thread and
the request's thread never run at the same time. -/
private structure Wires (p : Profile) where
  admin : Pg.Db
  /-- Empty until the root exists. -/
  root : IO.Ref Bytes
  /-- The signer machine, replayed from the inputs that the tap sees. -/
  shadow : IO.Ref Signer.Machine
  /-- The calls that the machine asked for since the last barrier. -/
  asked : IO.Ref (Array Call)
  seen : IO.Ref (Array Seen)
  /-- The output of the previous SHA-512 call. -/
  last : IO.Ref ByteArray
  /-- Armed once by a check below. -/
  fault : IO.Ref (Option Fault)
  /-- What happens to the next COMMIT of the service. -/
  write : IO.Ref Write
  /-- Hold requests at the boundaries. Off for uninterrupted runs. -/
  hold : IO.Ref Bool
  /-- The suite waits for a request that may be held. -/
  waiting : IO.Ref Bool
  arrived : IO.Ref (IO.Promise Stop)
  go : IO.Ref (IO.Promise Order)

namespace Wires

variable {p : Profile}

private def park (w : Wires p) (stage : Stage) : IO Unit := do
  unless ← w.hold.get do return
  unless ← w.waiting.get do
    throw <| IO.userError "a request that should have been denied reached a signing boundary"
  let go ← IO.Promise.new
  w.go.set go
  (← w.arrived.get).resolve (.parked stage)
  match ← IO.wait go.result with
  | .proceed => pure ()
  | .abort => throw <| IO.userError "interrupted at a barrier"

/-- Sees every input of the signer machine, before the machine does. -/
private def tap (w : Wires p) (x : Signer.Input) : IO Unit := do
  let M ← w.shadow.get
  let r := Signer.step p M x
  w.shadow.set r.machine
  match x, r.output, M.work with
  | .wrote .acknowledged, .reserved a, _ => w.park (.reserved a)
  | .wrote .acknowledged, _, .activating _ => w.park .activated
  | .enter, .call q, _ => w.asked.modify (·.push q)
  | .returned record, _, _ => w.park (.returned record)
  | _, _, _ => pure ()

/-- The provider of the service. Algorithm 12 computes the randomizer and
then hashes `toByte(2, 64) || r || root || toByte(leaf, 64) || M`. A
verification hashes the same bytes, but nothing computes its `r` first. -/
private def recording (w : Wires p) : Hashes IO := { openSSL with
  sha512 := fun input => do
    if input.size ≥ 256 && input[63]! == 2 && (input.extract 0 63).data.all (· == 0) then
      if ofArray (input.extract 64 128) == ofArray (← w.last.get) then
        let root ← w.root.get
        let durable ← if root.isEmpty then pure none else some <$> readBranch w.admin p root
        w.seen.modify (·.push ⟨ofArray (input.extract 128 192), ofArray (input.extract 192 256),
          ofArray (input.extract 256 input.size), durable⟩)
    if (← w.fault.get) == some .randomizer && input.size == 160 && input[63]! == 3 &&
        (input.extract 0 63).data.all (· == 0) then
      w.fault.set none
      throw <| IO.userError "injected: the provider failed inside XMSS"
    let out ← openSSL.sha512 input
    w.last.set out.val
    return out
  sha3_512 := fun input => do
    -- An image of the signer directory: an eight-byte length, then its label.
    let carries (label : String) : Bool :=
      input.size ≥ 8 + label.utf8ByteSize &&
        (input.extract 8 (8 + label.utf8ByteSize)).data == label.toUTF8.data
    let fault ← w.fault.get
    if (fault == some .mark && carries "cylor-mark-v1") ||
        (fault == some .identity && carries "cylor-signer-v1") then
      w.fault.set none
      throw <| IO.userError "injected: a write in the signer directory failed"
    if fault == some .admission && input.size == 32 then
      w.fault.set none
      throw <| IO.userError "injected: the provider failed on a token"
    openSSL.sha3_512 input }

/-- A session of the service whose COMMIT the suite controls once. -/
private def connect (w : Wires p) (conninfo : String) : IO Pg.Db := do
  let db ← Pg.Db.open conninfo
  let pid ← Pg.cell (← db.one "SELECT pg_backend_pid()::text" #[]) 0
  return { db with commit := do
    match ← w.write.swap .acknowledged with
    | .acknowledged => db.commit
    | .uncertain false =>
      -- The server ends the session before it sees COMMIT.
      let gone ← w.admin.one "SELECT pg_terminate_backend($1::integer, 5000)::text" #[some pid]
      unless ← Pg.cellFlag gone 0 do fail "the session did not end"
      db.commit
      fail "a COMMIT on an ended session was answered"
    | .uncertain true =>
      -- The transaction is durable and the service never learns it.
      db.commit
      db.close
      throw <| IO.userError "injected: the answer to COMMIT was lost" }

end Wires

private structure Rig (p : Profile) where
  w : Wires p
  A : Authority p
  /-- The suite's own copy of the key material, to frame what an entry
  should have signed. -/
  inst : V3.Instance p
  R : Digest64
  tokens : IO.Ref (List (Owner × Bytes))
  flight : IO.Ref (Option Flight)
  /-- Every tree and leaf that signed, for the life of the root. -/
  used : IO.Ref (List (Bytes × Bytes))
  /-- Where the released signatures and packages are listed. -/
  released : System.FilePath

/-- The database shows the address as spent. -/
private def spent : Branch → List Nat → Bool
  | .next n, [i] => i < n
  | .active j _ _, [i] => i ≤ j
  | .active j _ child, i :: rest => i == j && spent child rest
  | _, _ => false

private def sameJob : Job → Job → Bool
  | .plain a, .plain b => a == b
  | .publish a k m, .publish b j n => a == b && k == j && m == n
  | _, _ => false

private def denied : Denied → Report
  | .retired => .retired
  | _ => .publisher .refused

namespace Rig

variable {p : Profile}

private def trees (rig : Rig p) : IO (List (V3.SlotKeys p)) := do
  let kept ← rig.A.trees.get
  match ← rig.A.mode.get with
  | .live l => return (← l.publisher.session.slots.get) ++ kept
  | _ => return kept

private def keysOf (rig : Rig p) (slot : V3.Slot p) : IO (V3.SlotKeys p) := do
  match (← rig.trees).find? (·.slot.val == slot.val) with
  | some keys => return keys
  | none => rig.inst.slotKeys openSSL slot

/-- The call that an observed entry made. An entry that fails a check
comes back as a call that no scenario expects. -/
private def entry (rig : Rig p) (asked : Array Call) (s : Seen) : IO Call := do
  let size := 2 ^ height p.width
  let place := (← rig.trees).findSome? fun keys =>
    keys.blocks.findSome? fun block =>
      if block.publicKey.root == s.root then
        some (keys.slot.val ++ [block.number.val * size + value s.leaf]) else none
  let some address := place | return ⟨[], some ⟨note "unknown tree", s.input⟩⟩
  let fresh := !(← rig.used.get).contains (s.root, s.leaf)
  rig.used.modify ((s.root, s.leaf) :: ·)
  let reserved := (s.durable.map (spent · address)).getD false
  let matching ← asked.toList.filterM fun q => do
    if q.address != address then return false
    match ← rig.inst.frame openSSL rig.keysOf rig.R q with
    | some framed => return framed.input == s.input
    | none => return false
  match matching, fresh, reserved with
  | [q], true, true => return q
  | _, false, _ => return ⟨address, some ⟨note "a leaf signed twice", s.input⟩⟩
  | _, _, false => return ⟨address, some ⟨note "not reserved in the database", s.input⟩⟩
  | _, _, _ => return ⟨address, some ⟨note "not the call that the machine asked for", s.input⟩⟩

private def caller (rig : Rig p) (who : Owner) : IO Caller := do
  return ⟨who, (((← rig.tokens.get).find? (·.1 == who)).map (·.2)).getD []⟩

/-- Whether the service would take a request of this caller now. -/
private def admitted (rig : Rig p) (who : Caller) : IO Bool := do
  match ← rig.A.mode.get with
  | .live l =>
    return who.owner == l.owner &&
      ofArray (← openSSL.sha3_512 (toArray who.token)).val == l.credential
  | _ => return false

/-- Start the replay at the machine of the new owner generation. -/
private def follow (rig : Rig p) : IO Unit := do
  let .live l ← rig.A.mode.get | fail "no live session"
  rig.w.shadow.set (← requireSome (← l.publisher.session.machine.get) "no idle machine")

private def word (bytes : Bytes) : String :=
  if bytes.isEmpty then "-" else HistoryIO.hex bytes

private def releaseLine (key : Bytes) : Job → Answer → Option String
  | .plain r, .plain (.done (.signature bytes)) =>
    some s!"plain {word key} {word r.context} {word r.message} {word bytes}"
  | .publish app k document, .published _ _ (.done (.package bytes)) =>
    some s!"record {word key} {word app} {k} {word document} {word bytes}"
  | _, _ => none

/-- List what a request released, with what it was asked to sign. -/
private def keep (rig : Rig p) (job : Job) (answer : Answer) : IO Unit := do
  if let some line := releaseLine rig.A.publicKey job answer then
    IO.FS.withFile rig.released .append fun h => h.putStrLn line

private def work (rig : Rig p) (who : Caller) (job : Job) : IO Answer := do
  let answer ← match job with
    | .plain r => .plain <$> rig.A.plain who r.context r.message
    | .publish app k document => .published app k <$> rig.A.publish who app k document
  rig.keep job answer
  return answer

private def launch (rig : Rig p) (request : IO Answer) : IO Stop := do
  let arrived ← IO.Promise.new
  rig.w.arrived.set arrived
  rig.w.waiting.set true
  discard <| IO.asTask (prio := .dedicated) do
    let result ← request.toBaseIO
    (← rig.w.arrived.get).resolve (.finished result)
  let stop ← IO.wait arrived.result
  rig.w.waiting.set false
  return stop

private def resume (rig : Rig p) (order : Order) : IO Stop := do
  let arrived ← IO.Promise.new
  rig.w.arrived.set arrived
  rig.w.waiting.set true
  (← rig.w.go.get).resolve order
  let stop ← IO.wait arrived.result
  rig.w.waiting.set false
  return stop

private def answer : Answer → IO Report
  | .plain (.done (.signature bytes)) => return .publisher (.plain bytes)
  | .published app k (.done (.package bytes)) => return .publisher (.published app k bytes)
  | .published _ _ (.done .conflict) => return .publisher .conflict
  | .plain (.done .exhausted) | .published _ _ (.done .exhausted) => return .publisher .exhausted
  | .plain (.done .refused) | .published _ _ (.done .refused) => return .publisher .refused
  | .plain (.denied why) | .published _ _ (.denied why) => return denied why
  | .plain .halted | .published _ _ .halted => return .publisher .stopped
  | _ => fail "the service released a reply that leaves it closed"

/-- What the suite sees when a request stops or ends. -/
private def settle (rig : Rig p) (owner : Owner) (job : Job) : Stop → IO Report
  | .parked stage => do
    rig.flight.set (some ⟨owner, job, stage, false⟩)
    match stage with
    | .reserved a => return .publisher (.reserved a)
    | .returned _ =>
      let some q := (← rig.w.asked.get).back? | fail "XMSS returned and no call was asked for"
      return .publisher (.invoked q)
    | .activated =>
      -- The model is ready, but the real request still holds the gate.
      -- Try the client and supervisor directly, bypassing Rig.request's
      -- translation of a repeated submit into a continuation.
      let who ← rig.caller owner
      unless (← rig.A.plain who [1] [2]) matches .denied .busy do
        fail "a second submit entered after activation"
      unless (← rig.A.handoff owner (owner.principal + 1)) == .busy do
        fail "a handoff entered after activation"
      return .publisher .activated
    | .committed => return .publisher .committed
  | .finished (.error e) => do
    rig.flight.set none
    throw e
  | .finished (.ok a) => do
    rig.flight.set none
    answer a

/-- A request that must end without reaching a signing boundary. -/
private def direct (rig : Rig p) (who : Caller) (job : Job) : IO Report := do
  answer (← rig.work who job)

private def request (rig : Rig p) (actor : Owner) (action : Action) : IO Report := do
  let who ← rig.caller actor
  let flight ← rig.flight.get
  let mine := flight.filter (·.owner == actor)
  -- `enter`, `returned`, `finish` and `deliver` are boundaries of a request
  -- in flight, not requests. When none of this actor's waits there, the
  -- actor tries to sign and the service answers. Only an idle owner gets
  -- the answer from here: it has nothing to continue.
  let nothing : IO Report := do
    if flight.isNone && (← rig.admitted who) then return .publisher .refused
    rig.direct who (.plain ⟨[1], [2]⟩)
  let proceed (f : Flight) : IO Report := do rig.settle f.owner f.job (← rig.resume .proceed)
  match action, mine with
  | .submit job w, some f =>
    if f.stage matches .activated && sameJob f.job job then
      rig.w.write.set w
      proceed f
    else rig.direct who job
  | .submit job w, none =>
    if flight.isSome then rig.direct who job else
    rig.w.write.set w
    rig.settle actor job (← rig.launch (rig.work who job))
  | .enter, some f => if f.stage matches .reserved _ then proceed f else nothing
  | .returned record, some f =>
    match f.stage with
    | .returned result =>
      if f.taken then nothing else
      unless record == result do fail "the suite named a result that XMSS did not return"
      rig.flight.set (some { f with taken := true })
      return .withheld
    | _ => nothing
  | .finish w, some f =>
    if f.taken then
      rig.w.write.set w
      proceed f
    else nothing
  | .deliver, some f => if f.stage matches .committed then proceed f else nothing
  | .enter, none | .returned _, none | .finish _, none | .deliver, none => nothing
  | .read app k, _ =>
    match ← rig.A.read who app k with
    | .done found => return .publisher (.recovered found)
    | .denied why => return denied why
    | .halted => return .publisher .stopped
  | .load key, _ =>
    match ← rig.A.stored who key with
    | .done (some c) => return .loaded c
    | .done none => return .publisher .refused
    | .denied why => return denied why
    | .halted => return .publisher .stopped
  | .save key expected change w, _ =>
    rig.w.write.set w
    match ← rig.A.save who key expected change with
    | .done (.saved version) => return .saved version
    | .done .staleVersion => return .staleVersion
    | .done .refused => return .publisher .refused
    | .denied why => return denied why
    | .halted => return .publisher .stopped

private def control (rig : Rig p) : Control → IO Report
  | .owner owner token => do
    rig.tokens.modify ((owner, token) :: ·)
    rig.follow
    return .owner owner
  | .reader _ => fail "a reader token where an owner was expected"
  | .stopped => return .publisher .stopped
  | .refused => return .publisher .refused
  | .busy => return .busy
  | .retired => return .retired

private def handle (rig : Rig p) : Event → IO Report
  | .request actor action => rig.request actor action
  | .handoff expected principal w => do
    rig.w.write.set w
    rig.control (← rig.A.handoff expected principal)
  | .recover facts w => do
    rig.w.write.set w
    rig.control (← rig.A.recover facts)
  | .interrupt => do
    match ← rig.flight.get with
    | none => rig.control (← rig.A.stop)
    | some f =>
      -- The held request fails where it stands.
      match ← rig.settle f.owner f.job (← rig.resume .abort) with
      | .publisher .stopped => return .publisher .stopped
      | other => fail s!"a request went on after its barrier failed: {repr other}"
  | .retire => do
    if let some f ← rig.flight.get then discard <| rig.settle f.owner f.job (← rig.resume .abort)
    rig.control (← rig.A.retire)

/-- One contract event and the XMSS entries that it caused. -/
private def run (rig : Rig p) (e : Event) : IO (Report × List Call) := do
  let report ← rig.handle e
  rig.w.write.set .acknowledged
  let asked ← rig.w.asked.swap #[]
  let entries ← (← rig.w.seen.swap #[]).toList.mapM (rig.entry asked)
  return (report, entries)

private def close (rig : Rig p) : IO Unit := do
  if (← rig.flight.get).isSome then discard <| rig.resume .abort
  rig.flight.set none
  discard <| rig.A.stop
  rig.w.admin.close

end Rig

private structure Env where
  signer : String
  admin : String
  dir : String
  count : IO.Ref Nat

/-- A new root with a fresh seed, owned by principal 1 at generation zero. -/
private def build (env : Env) (p : Profile) : IO (Rig p) := do
  let admin ← Pg.Db.open env.admin
  let w : Wires p := {
    admin
    root := ← IO.mkRef []
    shadow := ← IO.mkRef Signer.start
    asked := ← IO.mkRef #[]
    seen := ← IO.mkRef #[]
    last := ← IO.mkRef .empty
    fault := ← IO.mkRef none
    write := ← IO.mkRef .acknowledged
    hold := ← IO.mkRef true
    waiting := ← IO.mkRef false
    arrived := ← IO.mkRef (← IO.Promise.new)
    go := ← IO.mkRef (← IO.Promise.new) }
  let number ← env.count.modifyGet fun n => (n, n + 1)
  let (A, made) ← Authority.create w.recording (w.connect env.signer)
    { tap := w.tap, deliver := w.park .committed } s!"{env.dir}/root-{number}" p first.principal
  let .owner owner token := made | fail s!"the root did not start: {← A.reason.get}"
  unless owner == first do fail "the first owner"
  w.root.set A.rootId
  let seed ← requireSome A.seed "seed"
  let rig : Rig p := {
    w, A
    inst := ← V3.Instance.derive openSSL p seed
    R := ← V3.rootId openSSL A.publicKey
    tokens := ← IO.mkRef [(owner, token)]
    flight := ← IO.mkRef none
    used := ← IO.mkRef []
    released := s!"{env.dir}/released" }
  rig.follow
  return rig

private def readerKey (rig : Rig p) (reader : Nat) (archive : Bool) : ReaderKey :=
  ⟨reader, rig.A.rootId, app, 2, archive⟩

private def port (rig : Rig p) (archive : Bool) : IO Port := do
  let key := readerKey rig 7 archive
  unless (← rig.A.createReader key) matches .reader _ do fail "reader provisioning"
  return {
    key
    hash := fun input => do return ofArray (← openSSL.sha3_512 (toArray input)).val
    run := rig.run
    branch := readBranch rig.w.admin p rig.A.rootId
    record := do
      match ← rig.flight.get with
      | some ⟨_, _, .returned record, _⟩ => return record
      | _ => fail "no result is held"
    close := rig.close }

private def start (env : Env) : Start := fun p archive => do port (← build env p) archive

/-- A copy of the first owner's signer that kept its seed, its trees and
the branch it started from, and never heard of the handoff. It makes a
real XMSS call at the position it believes is next. Nothing in the
database changes, and the service refuses the actor all the same. Only
the trace at the provider shows the call. -/
private def clone (rig : Rig p) : IO Unit := do
  let asked := Signer.step p (Signer.resume 0 (.next 0)) (.sign ⟨[1], [2]⟩)
  let held := (Signer.step p asked.machine (.wrote .acknowledged)).machine.state
  let some framed ← rig.inst.frame openSSL rig.keysOf rig.R ⟨[0], some ⟨[1], [2]⟩⟩
    | fail "framing"
  let keys ← rig.keysOf (V3.rootSlot p)
  let signed ← keys.blocks.findSomeM? fun block =>
    Xmss.signReserved rig.w.recording block held held.epoch framed.input
  unless signed.isSome do fail "the clone did not sign"

private def staleWorker (env : Env) : Start := fun p archive => do
  let rig ← build env p
  let inner ← port rig archive
  let transferred ← IO.mkRef false
  return { inner with run := fun e => do
    if let .request who .enter := e then
      if who == first && (← transferred.get) then clone rig
    let (out, entries) ← inner.run e
    if let .owner _ := out then transferred.set true
    return (out, entries) }

/-! Checks beyond the shared suite. Each uses the service as it is. -/

private def plain : Job := .plain ⟨[1], [2]⟩
private def trusted : Evidence := ⟨true, true, true, true⟩

private def expect (label : String) (rig : Rig p) (e : Event) (want : Report)
    (calls : List Call := []) : IO Unit := do
  let (got, entries) ← rig.run e
  unless got == want && entries == calls do
    fail s!"{label}: expected {repr want} with {repr calls}, got {repr got} with {repr entries}"

private def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- The statement must fail for the stated reason. -/
private def refusedBy (db : Pg.Db) (reason sql : String) (params : Array (Option String)) :
    IO Unit := do
  db.begin
  let result ← (db.exec sql params).toBaseIO
  db.rollback
  match result with
  | .ok rows => fail s!"accepted with {rows.size} rows: {sql}"
  | .error e => unless has (toString e) reason do fail s!"{sql} failed otherwise: {e}"

/-- Another signer takes the root while a request waits before XMSS. The
request's last check before entry sees it, and no XMSS call is made. -/
private def fencedBeforeEntry (env : Env) : IO Unit := do
  let rig ← build env (.ofByte 0)
  try
    expect "reserve" rig (.request first (.submit plain .acknowledged)) (.publisher (.reserved [0]))
    rig.w.admin.change 1 ("UPDATE cylor.root SET generation = generation + 1, version = " ++
      "version + 1, credential = sha512(credential) WHERE root_id = decode($1, 'hex') " ++
      "RETURNING 1") #[Pg.hex rig.A.rootId]
    expect "fenced before entry" rig (.request first .enter) (.publisher .stopped)
    unless (← readBranch rig.w.admin (.ofByte 0) rig.A.rootId) == .next 1 do
      fail "the reserved position is not spent"
    -- The fenced signer starts again only as a new generation.
    expect "old token" rig (.request first (.submit plain .acknowledged)) (.publisher .refused)
    expect "recovery" rig (.recover trusted .acknowledged) (.owner ⟨1, 2⟩)
    expect "next position" rig (.request ⟨1, 2⟩ (.submit plain .acknowledged))
      (.publisher (.reserved [1]))
  finally
    rig.close

/-- XMSS is entered and its first hash call fails. The signer machine
counts the entry, the provider never sees a message hash, nothing is
released, and the position stays spent: the next signature is at the next
one. -/
private def failedPrimitive (env : Env) : IO Unit := do
  let p : Profile := .ofByte 0
  let rig ← build env p
  try
    expect "reserve" rig (.request first (.submit plain .acknowledged)) (.publisher (.reserved [0]))
    rig.w.fault.set (some .randomizer)
    let report ← rig.handle (.request first .enter)
    let asked ← rig.w.asked.swap #[]
    let seen ← rig.w.seen.swap #[]
    unless report == .publisher .stopped do fail s!"a failed primitive gave {repr report}"
    unless (← rig.w.fault.get).isNone do fail "XMSS was not entered"
    unless asked.toList == [(⟨[0], some ⟨[1], [2]⟩⟩ : Call)] do fail "the entry was not counted once"
    unless seen.isEmpty do fail "a message hash followed the failed randomizer"
    unless (← readBranch rig.w.admin p rig.A.rootId) == .next 1 do
      fail "the position of the failed call is not spent"
    expect "stopped" rig (.request first (.submit plain .acknowledged)) (.publisher .refused)
    let .owner owner token ← rig.A.recover trusted | fail "recover"
    rig.w.hold.set false
    let .done (.signature bytes) ← rig.A.plain ⟨owner, token⟩ [1] [2] | fail "the next signature"
    unless (← V3.verify openSSL rig.A.publicKey [1] [2] bytes) == some [1] do
      fail "the signature after a failed call is not at the next position"
  finally
    rig.close

private def deepest (f : Nat → Branch) : Branch → Branch
  | .next n => f n
  | .active i cert child => .active i cert (deepest f child)

/-- Burn the next position of the slot at `level` and drop what is below. -/
private def rollover : Nat → Branch → Branch
  | 0, .active i _ _ => .next (i + 2)
  | level + 1, .active i cert child => .active i cert (rollover level child)
  | _, branch => branch

/-- Sixteen active slots in the database: every level writes, reads back
in its numeric order and survives a rollover higher up. This is a storage
check. The certificates have the layout of the profile and no signature
in them, and nothing signs. -/
private def deepBranch (env : Env) : IO Unit := do
  let p : Profile := .ofByte 0xF0
  let zeros (n : Nat) : Bytes := List.replicate n 0
  let certificate := (childRecord p).put
    ⟨0, zeros 64, ⟨zeros 64, [⟨zeros 64, zeros 64⟩]⟩, ⟨0, zeros 64, zeros (131 * 64), zeros 640⟩⟩
  unless ((childRecord p).decode certificate).isSome do fail "the layout of the test certificate"
  let db ← Pg.Db.open env.signer
  try
    let rootId ← random 64
    let service ← random 64
    let credential ← random 64
    let publicKey := note "a storage check without a key"
    prepare db rootId
    unless ← createRoot db p rootId publicKey service credential 1 do fail "deep root"
    let vault ← Vault.create db p rootId fun _ _ => pure ()
    let .ok (_, start) ← vault.acquire ⟨.created, publicKey, service, 0, 0, credential⟩
      | fail "deep root owner"
    let mut branch := start
    for level in [:15] do
      let burned := deepest (fun n => .next (n + 1)) branch
      unless (← vault.commit 0 branch burned) == .acknowledged do
        fail s!"burn at level {level}: {← vault.trouble.get}"
      let installed := deepest (fun _ => .active 0 certificate (.next 0)) burned
      unless (← vault.commit 0 burned installed) == .acknowledged do
        fail s!"installation below level {level}: {← vault.trouble.get}"
      branch := installed
    unless (levels none branch).map (·.1) == List.replicate 15 1 ++ [0] do fail "sixteen levels"
    unless (← readBranch db p rootId) == branch do fail "sixteen levels do not read back"
    let rolled := rollover 3 branch
    unless (← vault.commit 0 branch rolled) == .acknowledged do
      fail s!"rollover: {← vault.trouble.get}"
    unless (← readBranch db p rootId) == rolled && (levels none rolled).length == 4 do
      fail "a rollover at level 3 does not leave four levels"
  finally
    db.close

/-- What the checks on real records share: one root at profile 0, five
published records and a compact reader that holds them. -/
private structure Scene where
  rig : Rig (Profile.ofByte 0)
  key : ReaderKey
  /-- The reader's token. -/
  pass : Bytes
  who : Caller
  /-- The package and the skip entry of each record. -/
  rows : Array (Bytes × Bytes)
  /-- The reader's checkpoint after the five records. -/
  held : Checkpoint

/-- The document of record `k`. -/
private def page (k : Nat) : Bytes := be 2 (2560 + k)

namespace Scene

private def root (s : Scene) : Option String := Pg.hex s.rig.A.rootId

private def record (s : Scene) (k : Nat) : IO Reader.Record := do
  return .ofBytes (page k) (← requireSome s.rows[k]? "row").1

private def stored (s : Scene) (who : Caller) : IO Checkpoint := do
  let .done (.ok c) ← s.rig.A.checkpoint who s.key s.pass | fail "checkpoint"
  return c

end Scene

/-- Real records through the service and the reference reader: linked,
bridged, rejected, and reopened from stored rows after a restart. A
reader's requests need that reader's token. -/
private def readerRecords (rig : Rig (Profile.ofByte 0)) : IO Scene := do
  rig.w.hold.set false
  let A := rig.A
  let mut who ← rig.caller first
  let doc := page
  let mut rows : Array (Bytes × Bytes) := #[]
  for k in [:5] do
    let out ← A.publish who app k (doc k)
    rig.keep (.publish app k (doc k)) (.published app k out)
    let .done (.package package) := out | fail s!"publish {k}"
    let .done (some (stored, skip)) ← A.read who app k | fail s!"read {k}"
    unless stored == package do fail "the released package is not the stored one"
    rows := rows.push (package, skip)
  let .done (.signature _) ← A.plain who [1] [2] | fail "plain signature"
  unless (← rig.w.seen.swap #[]).size == 6 do fail "six signatures need six XMSS calls"
  -- Credentials. Only the owner with the token of its generation is taken.
  for wrong in [⟨who.owner, []⟩, ⟨⟨2, 0⟩, who.token⟩, ⟨⟨1, 1⟩, who.token⟩] do
    unless (← A.read wrong app 0) matches .denied .refused do fail "a wrong credential was taken"
  -- The reference reader on the service's records.
  let key := readerKey rig 8 false
  let .reader issued ← A.createReader key | fail "reader"
  let mut pass := issued
  unless (← A.createReader key) == .refused do fail "a reader was created twice"
  let .reader other ← A.createReader (readerKey rig 9 false) | fail "second reader"
  let record (k : Nat) : IO Reader.Record := do
    return .ofBytes (doc k) (← requireSome rows[k]? "row").1
  let receive (who : Caller) (pass : Bytes) (k : Nat) (document : Option Bytes := none)
      (bridge : Option Bytes := none) : IO Reader.Decision := do
    let r ← record k
    let delivery : Reader.Delivery := { bridge := bridge.map toArray }
    match ← A.receive who key pass (.ofBytes (document.getD r.document) r.package) delivery with
    | .done (.ok decision) => return decision
    | _ => fail s!"receive {k}"
  let stored (who : Caller) (pass : Bytes) : IO Checkpoint := do
    let .done (.ok c) ← A.checkpoint who key pass | fail "checkpoint"
    return c
  -- A reader's requests need the reader's own token next to the owner's.
  for wrong in [[], other, who.token] do
    unless (← A.receive who key wrong (← record 0) {}) matches .done .refused do
      fail "a record was taken without the reader's token"
    unless (← A.checkpoint who key wrong) matches .done .refused do
      fail "a checkpoint was shown without the reader's token"
  unless (← A.checkpoint ⟨⟨2, 0⟩, who.token⟩ key pass) matches .denied .refused do
    fail "a reader's token stood in for the owner's"
  unless (← stored who pass).version == 0 do fail "a refused reader request changed the reader"
  unless (← receive who pass 0) matches .accept .linked _ do fail "record 0"
  unless (← receive who pass 1 (document := some [9])) matches .reject _ do fail "wrong document"
  unless (← receive who pass 3) matches .reject _ do fail "a gap without a bridge"
  let bridge := (← requireSome rows[1]? "row").2 ++ (← requireSome rows[2]? "row").2
  unless (← receive who pass 3 (bridge := some bridge)) matches .accept .bridged _ do
    fail "bridge"
  let c ← stored who pass
  unless c.version == 2 && c.count == 4 && c.gaps == [(1, 3)] && c.retained.length == 1 do
    fail "checkpoint after the bridge"
  -- A new token for the reader. The earlier one opens nothing, the
  -- checkpoint is the same, and the other reader keeps its own.
  let .reader renewed ← A.rekeyReader key | fail "new reader token"
  unless (← A.checkpoint who key pass) matches .done .refused do fail "a replaced reader token"
  pass := renewed
  unless (← stored who pass) == c do fail "a new reader token changed the checkpoint"
  unless (← A.checkpoint who (readerKey rig 9 false) other) matches .done (.ok _) do
    fail "the other reader lost its token"
  unless (← A.rekeyReader (readerKey rig 10 false)) == .refused do
    fail "a token for a reader that does not exist"
  -- A new generation rebuilds the reader from the stored rows.
  unless (← A.stop) == .stopped do fail "stop"
  let .owner owner token ← A.recover trusted | fail "recover"
  who := ⟨owner, token⟩
  unless (← receive who pass 4) matches .accept .linked _ do fail "record 4 after a restart"
  let c ← stored who pass
  unless c.version == 3 && c.count == 5 && c.gaps == [(1, 3)] do fail "checkpoint after restart"
  return ⟨rig, key, pass, who, rows, c⟩

/-- The guards of the schema, for the signer role and for the schema
owner, and what a new session refuses. Leaves the service stopped. -/
private def schemaAndSessions (env : Env) (s : Scene) (signer : Pg.Db) : IO Unit := do
  let A := s.rig.A
  let root := s.root
  let admin := s.rig.w.admin
  -- What the schema refuses, whoever asks.
  for db in [signer, admin] do
    for (reason, sql) in [
        ("cylor: every change advances the state version",
          "UPDATE cylor.root SET version = version WHERE root_id = decode($1, 'hex')"),
        ("cylor: every change advances the state version",
          "UPDATE cylor.root SET version = version - 1 WHERE root_id = decode($1, 'hex')"),
        ("cylor: the owner generation advances by one",
          "UPDATE cylor.root SET generation = generation - 1, version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: the owner changes only with its generation",
          "UPDATE cylor.root SET credential = sha512(credential), version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: the identity of a root never changes",
          "UPDATE cylor.root SET public_key = '\\x00'::bytea, version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: a slot only advances by one position",
          "UPDATE cylor.branch SET next_position = next_position - 1 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: a slot only advances by one position",
          "UPDATE cylor.branch SET next_position = next_position + 2 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: the root slot is never removed",
          "DELETE FROM cylor.branch WHERE root_id = decode($1, 'hex')"),
        ("cylor: a new slot starts at position zero",
          "INSERT INTO cylor.branch VALUES (decode($1, 'hex'), 1, 5, '\\x00'::bytea)"),
        ("cylor: an application grows by one record",
          "UPDATE cylor.application SET count = count - 1 WHERE root_id = decode($1, 'hex')"),
        ("cylor: a record follows the head of its application",
          "INSERT INTO cylor.publication SELECT app_id, decode(repeat('ff', 48), 'hex'), " ++
          "decode(repeat('00', 64), 'hex'), decode(repeat('00', 64), 'hex'), '\\x00'::bytea, '\\x00'::bytea " ++
          "FROM cylor.application WHERE root_id = decode($1, 'hex')"),
        ("cylor: every change advances the reader version",
          "UPDATE cylor.reader SET count = 0 WHERE root_id = decode($1, 'hex')"),
        ("cylor: a reader token changes on its own",
          "UPDATE cylor.reader SET credential = sha512(credential), version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: the pins of a reader never change",
          "UPDATE cylor.reader SET archive = NOT archive, version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex')"),
        ("cylor: a reader never goes back",
          "UPDATE cylor.reader SET count = count - 1, version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex') AND reader_id = 8"),
        ("cylor: a reader adopts only with its first record",
          "UPDATE cylor.reader SET adopted = 1, version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex') AND reader_id = 8"),
        -- Reader 9 is empty: an adoption mark without its record.
        ("cylor: a reader adopts only with its first record",
          "UPDATE cylor.reader SET adopted = 1, version = version + 1 " ++
          "WHERE root_id = decode($1, 'hex') AND reader_id = 9")] do
      refusedBy db reason sql #[root]
  for (table, column) in [("root", "root_id"), ("application", "root_id"),
      ("reader", "root_id"), ("reader_gap", "root_id")] do
    let sql := s!"DELETE FROM cylor.{table} WHERE {column} = decode($1, 'hex')"
    refusedBy signer "permission denied" sql #[root]
    refusedBy admin "cylor: " sql #[root]
  let records := "cylor.publication WHERE app_id IN (SELECT app_id FROM cylor.application " ++
    "WHERE root_id = decode($1, 'hex'))"
  for sql in [s!"DELETE FROM {records}", s!"UPDATE cylor.publication SET package = '\\x00'::bytea " ++
      "WHERE app_id IN (SELECT app_id FROM cylor.application WHERE root_id = decode($1, 'hex'))"] do
    refusedBy signer "permission denied" sql #[root]
    refusedBy admin "cylor: publication is append-only" sql #[root]
  refusedBy signer "permission denied" "TRUNCATE cylor.publication" #[]
  refusedBy admin "cylor: publication is append-only" "TRUNCATE cylor.publication" #[]
  -- What a new session refuses.
  let refuses (label reason : String) (readOnly : Bool) : IO Unit := do
    let db ← Pg.Db.open env.signer
    -- Appending a second libpq 'options' would discard the signer's role.
    if readOnly then discard <| db.exec "SET default_transaction_read_only = on" #[]
    let result ← (prepare db A.rootId).toBaseIO
    db.close
    match result with
    | .ok _ => fail s!"a session was trusted: {label}"
    | .error e => unless has (toString e) reason do fail s!"{label} failed otherwise: {e}"
  refuses "second session on one root" "another session works on this root" false
  refuses "read-only session" "read-only" true
  discard <| admin.exec "CREATE UNLOGGED TABLE cylor.unlogged_probe (x integer)" #[]
  unless (← A.stop) == .stopped do fail "stop"
  try
    refuses "unlogged table" "a table is not logged" false
    unless (← A.recover trusted) == .stopped do fail "recovery with an unlogged table"
  finally
    discard <| admin.exec "DROP TABLE cylor.unlogged_probe" #[]

private def checkPackedHex : IO Unit := do
  let check (s : String) : IO Unit := do
    unless (Pg.unhexPacked s).map ofArray == Pg.unhex s do fail "packed PostgreSQL hex"
    if let some packed := Pg.unhexPacked s then
      unless Pg.hexPacked packed == s do fail "noncanonical packed PostgreSQL parameter"
  for a in [:128] do
    for b in [:128] do
      check (String.mk [Char.ofNat a, Char.ofNat b])
  for s in ["", "-", "a", "000", "ff00AA", "00é0", "00aaff10"] do check s
  let allBytes : Bytes := List.finRange 256
  unless some (Pg.hexPacked (toArray allBytes)) == Pg.hex allBytes do
    fail "packed hex differs from list hex"

/-- Observe a real package at the database boundary. A refusal after
fetching the archive would give the right reply but use the memory. -/
private def checkArchiveLoad (v : Vault) (key : ReaderKey) (c : Checkpoint)
    (evidenceBatches : Array Nat := #[]) : IO Unit := do
  let some sample := c.retained.head? | fail "empty test archive"
  let package := Pg.hex sample.record.package
  let fetched ← IO.mkRef false
  let cursor ← IO.mkRef false
  let batches ← IO.mkRef #[]
  let db := { v.db with exec := fun sql params => do
    let rows ← v.db.exec sql params
    if rows.any (·.contains package) then fetched.set true
    if sql.startsWith "FETCH FORWARD" then
      cursor.set true
      if let some r := rows[0]? then
        if r.size == 11 then batches.modify (·.push rows.size)
    return rows }
  let watched := { v with db := db }
  let charge (r : Signed) := 160 + r.record.document.length + r.record.package.length
  let retained := c.retained.foldl (fun n r => n + charge r) (96 * c.gaps.length)
  let limit := c.conflicts.foldl (fun n e =>
    n + charge e.first + charge e.second + (e.bridge.map (·.bytes.length)).getD 0) retained
  unless (← watched.loadArchive key (limit - 1)).isNone && !(← fetched.get) && !(← cursor.get) do
    fail "an over-budget archive was fetched"
  unless (← watched.loadArchive key limit) == some (c, limit) && (← fetched.get) do
    fail "an archive at the limit was not fetched intact"
  unless (← batches.get) == evidenceBatches do fail "conflict fetch sizes"

/-- Damaged and lost reader rows, a failed token hash, a lost database
session and a failed write of `DIR/mark`. Each stops the service, and a
recovery goes on from the stored state. Gives the last owner. -/
private def damagedState (s : Scene) : IO Caller := do
  let p : Profile := .ofByte 0
  let rig := s.rig
  let A := rig.A
  let admin := rig.w.admin
  let root := s.root
  let key := s.key
  let pass := s.pass
  let c := s.held
  let doc := page
  let record := s.record
  let stored (who : Caller) (_ : Bytes) : IO Checkpoint := s.stored who
  let mut who := s.who
  -- A stored reader record that no longer verifies. The rows are changed
  -- by the schema owner, as damage or a wrong restore would. Neither a
  -- checkpoint nor a new record is answered from them.
  let damage (document : Bytes) : IO Unit :=
    admin.change 1 ("UPDATE cylor.reader_record SET document = decode($2, 'hex') WHERE " ++
      "root_id = decode($1, 'hex') AND reader_id = 8 RETURNING 1") #[root, Pg.hex document]
  damage [9]
  let .owner owner token ← A.recover trusted | fail "recover"
  unless (← A.checkpoint ⟨owner, token⟩ key pass) matches .halted do
    fail "a checkpoint was reported from a record that does not verify"
  let .owner owner token ← A.recover trusted | fail "recover"
  unless (← A.receive ⟨owner, token⟩ key pass (← record 4) {}) matches .halted do
    fail "a reader was rebuilt from a record that does not verify"
  damage (doc 4)
  let .owner owner token ← A.recover trusted | fail "recover"
  who := ⟨owner, token⟩
  unless (← stored who pass) == c do fail "the repaired reader"
  -- A row of the reader is lost. The reader's own counts show it, and a
  -- shorter checkpoint with a longer verified prefix is never reported.
  -- The row is removed by the schema owner with the guards off.
  unless (← A.stop) == .stopped do fail "stop"
  discard <| admin.exec "ALTER TABLE cylor.reader_gap DISABLE TRIGGER USER" #[]
  try
    admin.change 1 ("DELETE FROM cylor.reader_gap WHERE root_id = decode($1, 'hex') AND " ++
      "reader_id = 8 RETURNING 1") #[root]
  finally
    discard <| admin.exec "ALTER TABLE cylor.reader_gap ENABLE TRIGGER USER" #[]
  let .owner owner token ← A.recover trusted | fail "recover"
  unless (← A.checkpoint ⟨owner, token⟩ key pass) matches .halted do
    fail "a reader that lost a gap reported a checkpoint"
  admin.change 1 ("INSERT INTO cylor.reader_gap (root_id, reader_id, seq, first_index, " ++
    "end_index) VALUES (decode($1, 'hex'), 8, 2, 1, 3) RETURNING 1") #[root]
  let .owner owner token ← A.recover trusted | fail "recover"
  who := ⟨owner, token⟩
  unless (← stored who pass) == c do fail "the reader with its gap back"
  -- An archive reader loses a gap row and the count of it at once, so its
  -- rows still agree with each other. Its kept indexes 0, 3 and 4 say that
  -- one gap is missing, and no checkpoint is reported.
  let shelf := readerKey rig 11 true
  let .reader card ← A.createReader shelf | fail "archive reader"
  let bridge := (← requireSome s.rows[1]? "row").2 ++ (← requireSome s.rows[2]? "row").2
  for (k, proof) in [(0, none), (3, some bridge), (4, none)] do
    let delivery : Reader.Delivery := { bridge := proof.map toArray }
    unless (← A.receive who shelf card (← record k) delivery) matches .done (.ok (.accept _ _)) do
      fail s!"archive record {k}"
  let .done (.ok kept) ← A.checkpoint who shelf card | fail "archive checkpoint"
  unless kept.version == 3 && kept.gaps == [(1, 3)] && kept.retained.length == 3 do
    fail "the archive reader after three records"
  let .live live ← A.mode.get | fail "no live session"
  checkArchiveLoad live.vault shelf kept
  unless (← A.stop) == .stopped do fail "stop"
  let unguarded (work : IO Unit) : IO Unit := do
    for table in ["reader", "reader_gap"] do
      discard <| admin.exec s!"ALTER TABLE cylor.{table} DISABLE TRIGGER USER" #[]
    try work
    finally
      for table in ["reader", "reader_gap"] do
        discard <| admin.exec s!"ALTER TABLE cylor.{table} ENABLE TRIGGER USER" #[]
  let shelfRow := " WHERE root_id = decode($1, 'hex') AND reader_id = 11 RETURNING 1"
  unguarded do
    admin.change 1 ("DELETE FROM cylor.reader_gap" ++ shelfRow) #[root]
    admin.change 1 ("UPDATE cylor.reader SET gaps = 0" ++ shelfRow) #[root]
  let .owner owner token ← A.recover trusted | fail "recover"
  unless (← A.checkpoint ⟨owner, token⟩ shelf card) matches .halted do
    fail "an archive reader reported a checkpoint without the gap that its records show"
  unless has (← A.reason.get) "coverage" do fail s!"reason: {← A.reason.get}"
  unguarded do
    admin.change 1 ("UPDATE cylor.reader SET gaps = 1" ++ shelfRow) #[root]
    admin.change 1 ("INSERT INTO cylor.reader_gap (root_id, reader_id, seq, first_index, " ++
      "end_index) VALUES (decode($1, 'hex'), 11, 2, 1, 3) RETURNING 1") #[root]
  let .owner owner token ← A.recover trusted | fail "recover"
  who := ⟨owner, token⟩
  let .done (.ok back) ← A.checkpoint who shelf card | fail "archive checkpoint after the repair"
  unless back == kept do fail "the archive reader with its gap back"
  -- Synthetic decisions at the storage boundary. Make the evidence
  -- distinguishable across two fetches, including null and empty bridges.
  let first ← requireSome kept.retained[2]? "oldest retained record"
  let second ← requireSome kept.retained[0]? "newest retained record"
  let mut expected := kept
  for i in [:17] do
    let bytes := if i == 0 then none else some (be (i-1) i)
    let e : Conflict := ⟨first, second, bytes.map Reader.pack⟩
    unless Vault.archiveGrowth (.conflict e) == 320 + first.record.document.length +
        first.record.package.length + second.record.document.length +
        second.record.package.length + (bytes.map List.length).getD 0 do fail "evidence growth"
    let .done (.saved _) ← A.save who shelf expected.version (.conflict e) | fail "evidence write"
    expected := { expected with version := expected.version + 1, conflicts := e :: expected.conflicts }
  let .live live ← A.mode.get | fail "no live session"
  checkArchiveLoad live.vault shelf expected #[16, 1]
  -- Four conflicts at exactly 256 KiB fit. One extra byte forces three
  -- per fetch. Finally a one-MiB bridge makes its row larger than the target.
  let padding := 262144 - Vault.archiveGrowth (.conflict ⟨first, second, none⟩)
  for (n, batches) in [(padding, #[4, 4, 4, 4, 2]), (padding + 1, #[3, 3, 3, 3, 3, 3, 1]),
      (1048576, Array.mkArray 20 1)] do
    let e : Conflict := ⟨first, second, some (Reader.pack (List.replicate n 42))⟩
    let .done (.saved _) ← A.save who shelf expected.version (.conflict e)
      | fail "large evidence write"
    expected := { expected with version := expected.version + 1, conflicts := e :: expected.conflicts }
    checkArchiveLoad live.vault shelf expected batches
  let .done (.ok loaded) ← A.checkpoint who shelf card | fail "archive with evidence"
  unless loaded == expected do fail "archive evidence after reload"
  -- The second attempt names the owner that the first recovery replaced.
  -- A failed token hash stops the service in both cases.
  let original := who
  for _ in [:2] do
    rig.w.fault.set (some .admission)
    unless (← A.read original app 0) matches .halted do
      fail "a failed token hash did not stop the service"
    unless (← rig.w.fault.get).isNone do fail "the token hash was not reached"
    let .owner owner token ← A.recover trusted | fail "recover after a failed token hash"
    who := ⟨owner, token⟩
  -- The service's database session ends while the service is idle. A
  -- handoff does not connect again: the service stops, the owner in the
  -- database stays, and only a recovery starts a generation.
  let ended ← admin.exec ("SELECT pg_terminate_backend(pid, 5000)::text FROM pg_locks " ++
    "WHERE locktype = 'advisory' AND classid = 1129270354") #[]
  unless ended.size == 1 do fail s!"{ended.size} sessions hold the lock of a root"
  unless (← A.handoff who.owner 2) == .stopped do
    fail "a handoff went on after the database session was lost"
  unless (← readRoot admin A.rootId false).owner == who.owner do
    fail "the owner changed in a handoff that stopped"
  let .owner owner token ← A.recover trusted | fail "recover after a lost session"
  unless owner == ⟨1, who.owner.generation + 1⟩ do fail "the recovered owner"
  who := ⟨owner, token⟩
  -- On its own live session the handoff commits, and the old token is refused.
  let .owner owner token ← A.handoff who.owner 2 | fail "handoff on a live session"
  unless owner == ⟨2, who.owner.generation + 1⟩ do fail "the owner after a handoff"
  unless (← A.read who app 0) matches .denied .refused do fail "the old owner after a handoff"
  who := ⟨owner, token⟩
  unless (← stored who pass) == c do fail "the reader after a handoff"
  let .done (.ok reopened) ← A.checkpoint who shelf card | fail "archive after a handoff"
  unless reopened == expected do fail "archive evidence after recovery and a reader switch"
  -- The record of the acknowledged state version cannot be written. The
  -- reservation is committed, so the position is spent, and nothing is
  -- signed for it. The database is then ahead of the record, never behind.
  discard <| rig.w.seen.swap #[]
  rig.w.fault.set (some .mark)
  unless (← A.plain who [1] [2]) matches .halted do fail "a failed mark write did not stop"
  unless (← rig.w.fault.get).isNone do fail "the mark was not written"
  unless (← rig.w.seen.swap #[]).isEmpty do fail "XMSS ran after a failed mark write"
  unless (← readBranch admin p A.rootId) == .next 7 do fail "the reservation is not spent"
  let .owner owner token ← A.recover trusted | fail "recover after a failed mark write"
  who := ⟨owner, token⟩
  let .done (.signature bytes) ← A.plain who [1] [2] | fail "plain after a failed mark write"
  unless (← V3.verify openSSL A.publicKey [1] [2] bytes) == some [7] do
    fail "the signature after a failed mark write is not at the next position"
  return who

/-- A database behind the signer's record, a retirement whose write fails
and a completed retirement with the guards that follow it. -/
private def restoreAndRetirement (s : Scene) (owner : Caller) (signer : Pg.Db) : IO Unit := do
  let rig := s.rig
  let A := rig.A
  let admin := rig.w.admin
  let root := s.root
  let mut who := owner
  -- A database that is older than this signer's own record. The rows are
  -- moved back by SQL with the guards off: a simulated restore.
  unless (← A.stop) == .stopped do fail "stop"
  let rewind (column sign : String) : IO Unit := do
    discard <| admin.exec "ALTER TABLE cylor.root DISABLE TRIGGER USER" #[]
    try
      admin.change 1 (s!"UPDATE cylor.root SET {column} = {column} {sign} 1 WHERE root_id = " ++
        "decode($1, 'hex') RETURNING 1") #[root]
    finally
      discard <| admin.exec "ALTER TABLE cylor.root ENABLE TRIGGER USER" #[]
  rewind "version" "-"
  unless (← A.recover trusted) == .stopped do fail "an older database was trusted"
  unless has (← A.reason.get) "behind" do fail s!"reason: {← A.reason.get}"
  rewind "version" "+"
  -- The same state version under an owner generation older than the one
  -- that the signer directory recorded: not this signer's history.
  rewind "generation" "-"
  unless (← A.recover trusted) == .stopped do fail "an older owner generation was trusted"
  unless has (← A.reason.get) "behind" do fail s!"reason: {← A.reason.get}"
  rewind "generation" "+"
  let .owner owner token ← A.recover trusted | fail "recover after the restore was undone"
  who := ⟨owner, token⟩
  -- Retirement whose write in the signer directory fails. This process
  -- signs nothing more and starts no generation again. The directory
  -- still holds the seed, which the process test shows after a restart.
  rig.w.fault.set (some .identity)
  unless (← A.retire) == .stopped do fail "an unconfirmed retirement was reported as done"
  unless has (← A.reason.get) "retirement was not confirmed" do fail s!"reason: {← A.reason.get}"
  unless (← A.plain who [1] [2]) matches .denied .stopped do
    fail "the signer went on after an unconfirmed retirement"
  unless (← A.recover trusted) == .stopped do fail "a generation started after a retirement began"
  -- Retirement. The row carries the mark, and the database then refuses
  -- every change of every row of the root.
  unless (← A.retire) == .retired do fail "retire"
  unless (← A.reason.get).isEmpty do fail s!"the database was not told: {← A.reason.get}"
  unless (← A.retire) == .retired && (← A.reason.get).isEmpty do fail "retire again"
  unless (← A.recover trusted) == .retired do fail "recovery of a retired root"
  unless (← A.plain who [1] [2]) matches .denied .retired do fail "a retired root signed"
  let own := " WHERE root_id = decode($1, 'hex')"
  let reader := own ++ " AND reader_id = 8"
  for sql in ["UPDATE cylor.root SET version = version + 1" ++ own,
      "UPDATE cylor.root SET retired = false, version = version + 1" ++ own,
      "UPDATE cylor.branch SET next_position = next_position + 1" ++ own,
      "UPDATE cylor.application SET count = count + 1" ++ own,
      "INSERT INTO cylor.application (root_id, app) VALUES (decode($1, 'hex'), '\\x77'::bytea)",
      "UPDATE cylor.reader SET version = version + 1" ++ reader,
      "UPDATE cylor.reader SET credential = sha512(credential)" ++ reader,
      "INSERT INTO cylor.reader (root_id, reader_id, app, revision, archive, credential, " ++
        "version, count, commitment) SELECT root_id, 99, app, 2, archive, credential, 0, 0, " ++
        "commitment FROM cylor.reader" ++ reader,
      "INSERT INTO cylor.reader_record SELECT root_id, reader_id, seq + 1, k, ordinal, " ++
        "commitment, document, package FROM cylor.reader_record" ++ reader,
      "DELETE FROM cylor.reader_record" ++ reader,
      "INSERT INTO cylor.reader_gap SELECT root_id, reader_id, seq + 100, first_index, " ++
        "end_index FROM cylor.reader_gap" ++ reader,
      "INSERT INTO cylor.reader_conflict (root_id, reader_id, seq, first_k, first_ordinal, " ++
        "first_commitment, first_document, first_package, second_k, second_ordinal, " ++
        "second_commitment, second_document, second_package) SELECT root_id, reader_id, 100, " ++
        "k, ordinal, commitment, document, package, k, ordinal, commitment, document, package " ++
        "FROM cylor.reader_record" ++ reader] do
    refusedBy signer "cylor: the root is retired" sql #[root]
    refusedBy admin "cylor: the root is retired" sql #[root]
  for db in [signer, admin] do
    refusedBy db "cylor: no live root for this record"
      ("INSERT INTO cylor.publication SELECT app_id, decode(repeat('ff', 48), 'hex'), head, " ++
        "head, '\\x00'::bytea, '\\x00'::bytea FROM cylor.application" ++ own) #[root]

/-- What a stored checkpoint may claim about its coverage. No database. -/
private def coverageRules : IO Unit := do
  let record (k : Nat) : Signed := ⟨k, k, [], .ofBytes [] []⟩
  let c (version count : Nat) (adopted : Option Nat) (gaps : List (Nat × Nat))
      (kept : List Nat) : Checkpoint :=
    ⟨version, count, [], none, adopted, gaps, kept.map record, []⟩
  let cases : List (String × Bool × Bool × Checkpoint) := [
    ("archive with its gap", true, true, c 3 5 none [(1, 3)] [4, 3, 0]),
    ("archive without the gap of its indexes", true, false, c 3 5 none [] [4, 3, 0]),
    ("archive with a gap that its indexes do not show", true, false, c 3 3 none [(0, 1)] [2, 1, 0]),
    ("archive that adopted record 2", true, true, c 2 4 (some 2) [] [3, 2]),
    ("archive that lost its adoption mark", true, false, c 2 4 none [] [3, 2]),
    ("archive bridged from the start", true, true, c 2 4 none [(0, 2)] [3, 2]),
    ("archive with a version beside its records", true, false, c 4 5 none [(1, 3)] [4, 3, 0]),
    ("compact with its gap", false, true, c 3 5 none [(1, 3)] [4]),
    ("compact that lost its gap", false, false, c 3 5 none [] [4]),
    ("compact that adopted record 2", false, true, c 1 3 (some 2) [] [2]),
    ("compact that lost its adoption mark", false, false, c 1 3 none [] [2]),
    ("compact with a conflict beside its gap", false, false, c 3 5 none [(1, 3)] [4] |> fun x =>
      { x with conflicts := [⟨record 0, record 0, none⟩] }),
    ("compact that adopted beyond its record", false, false, c 3 5 (some 9) [] [4]),
    ("compact with a gap in reverse", false, false, c 3 5 none [(3, 1)] [4]),
    ("compact with a gap beyond its record", false, false, c 3 5 none [(2, 7)] [4]),
    ("compact with a record at version 0", false, false, c 0 5 none [] [4]),
    ("compact with two records", false, false, c 2 5 none [] [4, 3]),
    ("empty reader", false, true, c 0 0 none [] []),
    ("empty reader with a gap", false, false, c 0 0 none [(0, 1)] [])]
  for (name, archive, expected, checkpoint) in cases do
    unless Vault.coherent archive checkpoint == expected do fail s!"coverage rule: {name}"

/-- A two-level root whose stored certificate is damaged in its last
byte. It still decodes, at the right position and with the right
descriptor, so the signer's own comparison passes. The service starts no
owner on it and spends nothing. -/
private def damagedCertificate (env : Env) : IO Unit := do
  let p : Profile := .ofByte 0x10
  let rig ← build env p
  try
    rig.w.hold.set false
    let A := rig.A
    let admin := rig.w.admin
    let root := Pg.hex A.rootId
    let who ← rig.caller first
    let .done (.signature bytes) ← A.plain who [1] [2] | fail "a signature on two levels"
    let some address ← V3.verify openSSL A.publicKey [1] [2] bytes
      | fail "the signature on two levels does not verify"
    unless address.length == 2 do fail "the address on two levels"
    let branch ← readBranch admin p A.rootId
    unless (Allocator.certificates branch).length == 1 do fail "one active certificate"
    unless (← A.stop) == .stopped do fail "stop"
    let flip : IO Unit := do
      discard <| admin.exec "ALTER TABLE cylor.branch DISABLE TRIGGER USER" #[]
      try
        admin.change 1 ("UPDATE cylor.branch SET certificate = set_byte(certificate, " ++
          "octet_length(certificate) - 1, get_byte(certificate, octet_length(certificate) - 1) " ++
          "# 1) WHERE root_id = decode($1, 'hex') AND certificate IS NOT NULL RETURNING 1") #[root]
      finally
        discard <| admin.exec "ALTER TABLE cylor.branch ENABLE TRIGGER USER" #[]
    flip
    let damaged ← readBranch admin p A.rootId
    unless damaged != branch && (Allocator.certificates damaged).length == 1 do
      fail "the damaged certificate does not decode as one"
    discard <| rig.w.seen.swap #[]
    unless (← A.recover trusted) == .stopped do fail "an owner started on a damaged certificate"
    unless has (← A.reason.get) "certificate" do fail s!"reason: {← A.reason.get}"
    unless (← A.plain who [1] [2]) matches .denied .stopped do
      fail "a request was taken on a damaged certificate"
    unless (← rig.w.seen.swap #[]).isEmpty do fail "XMSS ran on a damaged certificate"
    unless (← readBranch admin p A.rootId) == damaged do fail "a position was spent"
    flip
    unless (← readBranch admin p A.rootId) == branch do fail "the branch after the repair"
    let .owner owner token ← A.recover trusted | fail "recover after the repair"
    let .done (.signature bytes) ← A.plain ⟨owner, token⟩ [1] [2] | fail "signing after the repair"
    let some next ← V3.verify openSSL A.publicKey [1] [2] bytes
      | fail "the signature after the repair does not verify"
    unless next.length == 2 && next != address do fail "the address after the repair"
  finally
    rig.close

private def realReader (env : Env) : IO Unit := do
  let rig ← build env (.ofByte 0)
  try
    let s ← readerRecords rig
    let signer ← Pg.Db.open env.signer
    try
      schemaAndSessions env s signer
      let who ← damagedState s
      restoreAndRetirement s who signer
    finally
      signer.close
  finally
    rig.close

def main (args : List String) : IO Unit := do
  let [signer, admin, dir] := args
    | throw <| IO.userError "checkPostgres SIGNER-CONNINFO ADMIN-CONNINFO DIR"
  let env : Env := ⟨signer, admin, dir, ← IO.mkRef 0⟩
  checkPackedHex
  suite (start env)
  IO.println "ok    contract suite on the service"
  try
    suite (staleWorker env)
    throw <| IO.userError "missed stale worker"
  catch error =>
    unless (error.toString.splitOn "unexpected XMSS trace").length == 2 do throw error
  IO.println "ok    a cloned signer's XMSS call is caught at the provider"
  fencedBeforeEntry env
  IO.println "ok    an owner replaced before entry makes no XMSS call"
  failedPrimitive env
  IO.println "ok    a hash failure inside XMSS spends the position and releases nothing"
  deepBranch env
  IO.println "ok    sixteen levels write, read back in order and roll over (storage only)"
  coverageRules
  damagedCertificate env
  IO.println "ok    a damaged active certificate starts no owner and spends nothing"
  realReader env
  IO.println ("ok    real records, the reference reader and its tokens, schema guards, " ++
    "session checks, a handoff on a lost session, failed signer-directory writes, retirement")
  IO.println ("PASS  backend contract (PostgreSQL 17, the real service): 10 scenarios and a " ++
    "rejected stale-worker trace. Injected: where a request waits, lost COMMIT answers, " ++
    "reader decisions in the suite, five hash failures, one ended session, damaged and " ++
    "lost reader rows, a damaged certificate, two restores by SQL. Written by " ++
    "the driver: the reports for the boundaries of a held request.")
