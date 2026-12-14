/-
The signing authority for one root. It alone holds the seed. It takes
whole requests one at a time, from the first read to the reply, and runs
them on the reference's own publisher and reader rules over the
PostgreSQL state. Any failure stops it. It starts again only by a
recovery that the supervisor authorizes.
-/
import CylorPostgres
import CylorOpenSSL

namespace Cylor.Service

open Cylor.Crypto Cylor.Wire Cylor.Host Cylor.Pg Cylor.Postgres
open Cylor.HistoryIO (requireSome)
open Backend (Owner ReaderKey Signed Checkpoint Change Evidence)

/-! The signer directory: what must stay outside the database and outside
every client's reach. `DIR` holds the seed and the pins of the root. Its
lock is held for the life of the process, so one process per directory
loads the seed. `DIR/mark` holds the highest generation and state version
that the database acknowledged to this signer. -/

@[extern "cylor_local_lock"]
private opaque lockDirectory (path : @& String) (create : Bool) : IO UInt32
@[extern "cylor_local_read"]
private opaque readImage (dir : UInt32) : IO ByteArray
@[extern "cylor_local_stage"]
private opaque stage (dir : UInt32) (bytes : @& ByteArray) : IO Unit
@[extern "cylor_local_install"]
private opaque install (dir : UInt32) : IO Unit

private def identityLabel := ofArray "cylor-signer-v1".toUTF8
private def markLabel := ofArray "cylor-mark-v1".toUTF8

/-- A complete image with its checksum, staged, synced and renamed. -/
private def writeImage (hashes : Hashes IO) (dir : UInt32) (body : Bytes) : IO Unit := do
  let bytes := toArray body
  stage dir ((← hashes.sha3_512 bytes).val ++ bytes)
  install dir

private def loadImage (hashes : Hashes IO) (dir : UInt32) (read : Wire.Reader α) : IO α := do
  let image ← readImage dir
  let body := image.extract 64 image.size
  unless (← hashes.sha3_512 body).val.data == (image.extract 0 64).data do
    throw <| IO.userError "damaged signer file"
  requireSome (finish read (ofArray body)) "invalid signer file"

/-- Run the rest of a creation, after this run made the directory `path`.
A failure then says so: only such a directory may be removed. -/
private def unused (path : String) (work : IO α) : IO α := do
  try work catch e =>
    throw <| IO.userError (s!"{e}\ncreate made {path} and then failed. Its seed has signed " ++
      s!"nothing. Remove {path} before the next create.")

/-- Bytes from the system's entropy source. -/
def random (count : Nat) : IO Bytes := do
  let bytes ← IO.FS.withFile "/dev/urandom" .read fun h => h.read count.toUSize
  unless bytes.size == count do throw <| IO.userError "entropy source"
  return ofArray bytes

structure Identity where
  profile : Profile
  /-- Absent once the root is retired. -/
  seed : Option Digest64
  publicKey : Bytes
  /-- Names this directory in the root row. -/
  service : Bytes

private def Identity.put (i : Identity) : Bytes :=
  B identityLabel ++ [i.profile.toByte] ++ B ((i.seed.map (ofArray ·.val)).getD []) ++
    B i.publicKey ++ B i.service

private def Identity.read : Wire.Reader Identity := fun input => do
  let (label, a) ← readField input
  guard (label == identityLabel)
  let code :: b := a | none
  let (seed, c) ← readField b
  let (publicKey, d) ← readField c
  let (service, rest) ← readField d
  let seed ← if seed.isEmpty then pure none else some <$> digest? (toArray seed)
  return (⟨Profile.ofByte code, seed, publicKey, service⟩, rest)

structure Keep where
  hashes : Hashes IO
  dir : UInt32
  marks : UInt32
  identity : Identity
  /-- The generation and state version last recorded. -/
  mark : IO.Ref (Nat × Nat)

namespace Keep

private def putMark (generation version : Nat) : IO Bytes := do
  unless generation < 256 ^ 64 ∧ version < 256 ^ 64 do throw <| IO.userError "counter too large"
  return B markLabel ++ be 64 generation ++ be 64 version

private def readMark : Wire.Reader (Nat × Nat) := fun input => do
  let (label, a) ← readField input
  guard (label == markLabel)
  let (generation, b) ← readBytes 64 a
  let (version, rest) ← readBytes 64 b
  return ((value generation, value version), rest)

/-- A new directory with a fresh seed. `publicKey` is derived by the caller
from that seed before anything is written. The directory is made
exclusively: one that exists is never opened, locked or changed here. -/
def create (hashes : Hashes IO) (path : String) (profile : Profile) (freshSeed : IO Bytes)
    (derive : Digest64 → IO Bytes) : IO Keep := do
  let seed ← requireSome (digest? (toArray (← freshSeed))) "seed length"
  let identity : Identity := ⟨profile, some seed, ← derive seed, ← random 64⟩
  let dir ← lockDirectory path true
  unused path do
    writeImage hashes dir identity.put
    let marks ← lockDirectory (path ++ "/mark") true
    writeImage hashes marks (← putMark 0 0)
    return ⟨hashes, dir, marks, identity, ← IO.mkRef (0, 0)⟩

def «open» (hashes : Hashes IO) (path : String) : IO Keep := do
  let dir ← lockDirectory path false
  let identity ← loadImage hashes dir Identity.read
  let marks ← lockDirectory (path ++ "/mark") false
  return ⟨hashes, dir, marks, identity, ← IO.mkRef (← loadImage hashes marks readMark)⟩

/-- Durable before it returns. The mark never moves back. -/
def note (k : Keep) (generation version : Nat) : IO Unit := do
  let (_, recorded) ← k.mark.get
  if version < recorded then throw <| IO.userError "the state version moved back"
  writeImage k.hashes k.marks (← putMark generation version)
  k.mark.set (generation, version)

/-- Replace the identity by one without the seed. From then on no process
can load a seed from this directory. Copies of the seed elsewhere are the
operator's to destroy. -/
def retire (k : Keep) : IO Unit :=
  writeImage k.hashes k.dir { k.identity with seed := none }.put

end Keep

/-! The authority. -/

/-- Process callbacks. Only the slot builder is selectable in the ordinary
service. Tests can also observe effects and supply a disposable seed. -/
structure Probe where
  /-- Every input of the signer machine, before the machine sees it. -/
  tap : Signer.Input → IO Unit := fun _ => pure ()
  /-- A newly committed package is about to be released. -/
  deliver : IO Unit := pure ()
  /-- Only a disposable comparison can repeat a seed across two stores. -/
  freshSeed : IO Bytes := random 64
  /-- Same builder at creation, reload and each cache miss. -/
  buildSlot : (p : Profile) → Hashes IO → V3.Instance p → V3.Slot p → IO (V3.SlotKeys p) :=
    fun _ hashes inst => inst.slotKeys hashes

structure Live (p : Profile) where
  vault : Vault
  owner : Owner
  /-- SHA3-512 of the token that this generation accepts. -/
  credential : Bytes
  publisher : HistoryPublisher p

abbrev Mode (p : Profile) := Status (Live p)

/-- The reader that the last reader request worked on: its stored
checkpoint in full and the same checkpoint with every kept record
authenticated. -/
structure Desk where
  key : ReaderKey
  stored : Checkpoint
  verified : Reader.Checkpoint
  /-- Bytes charged to this archive, zero for a compact reader. -/
  used : Nat

def defaultArchiveBytes : Nat := 128 * 1024 * 1024

/-- One caller at a time drives an authority: the service loop is a single
thread. `gate` refuses a second request while one is held or re-entered.
It is not a lock for callers that run side by side. -/
structure Authority (p : Profile) where
  hashes : Hashes IO
  connect : IO Db
  probe : Probe
  keep : Keep
  seed : Option Digest64
  publicKey : Bytes
  rootId : Bytes
  /-- `true` while no request runs. Only ever swapped and set. -/
  gate : IO.Ref Bool
  mode : IO.Ref (Mode p)
  /-- Trees of the active slots. They depend on the seed alone, so a new
  owner generation in this process need not build them again. -/
  trees : IO.Ref (List (V3.SlotKeys p))
  desk : IO.Ref (Option Desk)
  archiveBytes : Nat
  /-- Why the authority last stopped, for the operator. -/
  reason : IO.Ref String
  /-- Retirement began in this process. No owner generation starts here
  again, whether or not the retirement was completed. -/
  retiring : IO.Ref Bool

/-- Who asks: an owner and the token issued for its generation. -/
structure Caller where
  owner : Owner
  token : Bytes

inductive Outcome (α : Type) where
  | denied (why : Denied)
  /-- The request failed part way. The authority has stopped. What the
  request reserved stays spent. -/
  | halted
  | done (answer : α)

/-- A reader can decline a request without stopping the signer. -/
inductive ReaderAnswer (α : Type) where
  | refused
  | archiveLimit
  | ok (value : α)

/-- The answer to a supervisor's command. -/
inductive Control where
  | owner (owner : Owner) (token : Bytes)
  /-- The token of a reader that was just created or given a new one. -/
  | reader (token : Bytes)
  | stopped
  | refused
  | busy
  | retired
  deriving DecidableEq, Repr

/-- The root slot's trees from the seed, the public key they give and `R`. -/
def rootKeys (hashes : Hashes IO) (probe : Probe) (p : Profile) (seed : Digest64) :
    IO (V3.SlotKeys p × Bytes × Bytes) := do
  let inst ← V3.Instance.derive hashes p seed
  let keys ← probe.buildSlot p hashes inst (V3.rootSlot p)
  let key : TrustedKey := ⟨p, ofArray inst.id.val, keys.descriptor⟩
  let publicKey ← requireSome key.encode "public key encoding"
  return (keys, publicKey, ofArray (← V3.rootId hashes publicKey).val)

namespace Authority

variable {p : Profile}

private def digest (A : Authority p) (token : Bytes) : IO Bytes := do
  return ofArray (← A.hashes.sha3_512 (toArray token)).val

/-- Drop the session and its connection. The trees stay. -/
private def halt (A : Authority p) (why : String) : IO Unit := do
  let mode ← A.mode.get
  if let .live l := mode then
    let built ← l.publisher.session.slots.get
    unless built.isEmpty do A.trees.set built
    let trouble ← l.vault.trouble.get
    A.reason.set (trouble.getD why)
    try l.vault.db.close catch _ => pure ()
    A.desk.set none
    A.mode.set mode.halt

/-- Every active certificate verifies under the public key, parent before
child, as an offline verifier checks it. The signer compares only the
position and the descriptor of a stored certificate, so without this a
damaged one would go into signatures that no verifier accepts. -/
private def certificatesVerify (A : Authority p) (branch : Allocator.Branch) : IO Bool := do
  let some key := TrustedKey.decode A.publicKey | return false
  let some N := digest? (toArray key.body.instanceId) | return false
  let R := ofArray (← V3.rootId A.hashes A.publicKey).val
  let mut D := key.body.root
  let mut P : List Nat := []
  for certificate in Allocator.certificates branch do
    let some c := (childRecord p).decode certificate | return false
    let input := childInput R P c.position c.disclosure ((descriptor p).put c.next)
    unless ← V3.verifyLevel A.hashes p N D P c.position c.disclosure input c.sig do
      return false
    D := c.next
    P := P ++ [c.position]
  return true

/-- Open the reference publisher for an owner generation that the
database has acknowledged on `vault`'s session, and go live with it. -/
private def serveOwner (A : Authority p) (seed : Digest64) (vault : Vault) (owner : Owner)
    (branch : Allocator.Branch) (credential : Bytes) : IO Unit := do
  unless ← A.certificatesVerify branch do
    throw <| IO.userError "an active certificate does not verify under the public key"
  let store ← vault.store owner A.publicKey branch
  match ← HistoryPublisher.open A.hashes store vault.ledger p seed A.probe.tap with
  | .error reply => throw <| IO.userError s!"the publisher did not open: {repr reply}"
  | .ok publisher =>
    unless publisher.publicKey == A.publicKey do
      throw <| IO.userError "stored key differs from the signer's"
    let session := publisher.session
    let publisher := { publisher with session := { session with
      buildSlot := A.probe.buildSlot p A.hashes session.inst } }
    session.slots.set (← A.trees.get)
    A.desk.set none
    A.mode.set (.live ⟨vault, owner, credential, publisher⟩)
    A.reason.set ""

/-- Connect, check the server, start an owner generation and open the
reference publisher on it. On any failure the authority stays stopped.
This is the only place that opens a session with the database. -/
private def start (A : Authority p) (intent : Intent) (token : Bytes) : IO Control := do
  let some seed := A.seed | return .retired
  if ← A.retiring.get then return .stopped
  match ← A.connect.toBaseIO with
  | .error e =>
    A.reason.set (toString e)
    return .stopped
  | .ok db =>
    try
      prepare db A.rootId
      let vault ← Vault.create db p A.rootId A.keep.note
      let credential ← A.digest token
      let (generation, floor) ← A.keep.mark.get
      match ← vault.acquire
          ⟨intent, A.publicKey, A.keep.identity.service, generation, floor, credential⟩ with
      | .error refusal =>
        db.close
        A.reason.set s!"the database refused this signer: {repr refusal}"
        return if refusal == .refused then .refused else .stopped
      | .ok (owner, branch) =>
        A.serveOwner seed vault owner branch credential
        return .owner owner token
    catch e =>
      try db.close catch _ => pure ()
      A.reason.set (toString e)
      return .stopped

/-- Take the gate for one request of the current owner. -/
private def request (A : Authority p) (who : Caller) (work : Live p → IO (Option α)) :
    IO (Outcome α) := do
  let free ← A.gate.swap false
  try
    let mode ← A.mode.get
    -- Check the token for every live request that took the gate, even
    -- with a stale owner. A provider failure stops the authority.
    if free then
      if let .live l := mode then
        unless (← A.digest who.token) == l.credential do return .denied .refused
    match admit free mode Live.owner who.owner with
    | .error why => return .denied why
    | .ok l =>
      let some answer ← work l | do
        A.halt "a request did not end cleanly"
        return .halted
      return .done answer
  catch e =>
    A.halt (toString e)
    return .halted
  finally
    if free then A.gate.set true

/-- One v3 signature at the next position. -/
def plain (A : Authority p) (who : Caller) (context document : Bytes) : IO (Outcome Reply) :=
  A.request who fun l => do
    let reply ← l.publisher.plain context document
    return if reply.clean then some reply else none

/-- Publish `document` as record `k` of `app`. A record that this request
committed is released from its stored row. -/
def publish (A : Authority p) (who : Caller) (app : Bytes) (k : Nat) (document : Bytes) :
    IO (Outcome Published) :=
  A.request who fun l => do
    let before ← l.vault.appended.get
    let reply ← l.publisher.publish app k document
    unless reply.clean do return none
    if let .package bytes := reply then
      if (← l.vault.appended.get) != before then
        let .row stored _ ← l.publisher.recover app k | return none
        unless stored == bytes do return none
        A.probe.deliver
    return some reply

/-- The committed package and skip entry of one record, if there is one. -/
def read (A : Authority p) (who : Caller) (app : Bytes) (k : Nat) :
    IO (Outcome (Option (Bytes × Bytes))) :=
  A.request who fun l => do
    match ← l.publisher.recover app k with
    | .row package skip => return some (some (package, skip))
    | .missing => return some none
    | .closed => return none

/-! Readers. -/

private def signedOf (e : Reader.Entry) : Signed :=
  ⟨e.endpoint.k, e.endpoint.ordinal, e.endpoint.commitment, e.record⟩

/-- A verified checkpoint and a stored one say the same. With `whole`,
every kept record is compared: once, when a reader is opened from its
rows. After a save only the newest record can differ, since both sides
put it in front of lists that agreed before. -/
private def agrees (frame : Reader.Config) (c : Reader.Checkpoint) (s : Checkpoint)
    (whole : Bool) : Bool :=
  let head := Reader.head frame c
  head.count == s.count && head.commitment == s.commitment &&
    head.nextOrdinal == (s.lastOrdinal.map (· + 1)).getD 0 &&
    c.adoptedAt == s.adopted && c.skipped == s.gaps &&
    (if whole then c.kept.map signedOf == s.retained
      else c.kept.head?.map signedOf == s.retained.head?)

/-- What one reader request works on. -/
private structure Bench extends Desk where
  frame : Reader.Config
  checks : Reader.Checks IO
  limit : Nat

/-- Admit a reader's request and give it the reader's verified checkpoint.

The request carries the reader's own token next to the owner's. Its
digest must be the one stored with that reader, so a token opens the one
reader it was issued for, under the pins of that reader.

On a cache miss, release the previous reader before loading another.
An archive must fit before any of its retained records are fetched.
The cached charge belongs to the same version as the checkpoint. -/
private def withReader (A : Authority p) (who : Caller) (key : ReaderKey) (pass : Bytes)
    (work : Live p → Bench → IO (Option (ReaderAnswer α))) : IO (Outcome (ReaderAnswer α)) :=
  A.request who fun l => do
    let some head ← l.vault.readerHead key | return some .refused
    unless (← A.digest pass) == head.credential do return some .refused
    let some pin ← History.pin A.hashes A.publicKey key.app | return none
    let genesis := (← History.initialHead (pin.domain A.hashes)).commitment
    let scope : Reader.Scope := ⟨A.publicKey, key.app, key.archive⟩
    let frame := Reader.frame scope genesis
    let checks := Host.checks A.hashes pin
    let known := (← A.desk.get).filter fun d => d.key == key && head.shows d.stored
    if let some d := known then
      return ← work l ⟨d, frame, checks, A.archiveBytes⟩
    A.desk.set none
    let loaded ← if key.archive then l.vault.loadArchive key A.archiveBytes
      else do pure ((← l.vault.loadReader key).map fun c => (c, 0))
    let some (stored, used) := loaded
      | return some (if key.archive then .archiveLimit else .refused)
    let image : Reader.Stored :=
      ⟨⟨stored.adopted, stored.gaps⟩, scope, stored.retained.map (·.record)⟩
    let some verified ← Reader.reopenM frame checks image | return none
    unless agrees frame verified stored true do return none
    let desk : Desk := ⟨key, stored, verified, used⟩
    A.desk.set (some desk)
    work l ⟨desk, frame, checks, A.archiveBytes⟩

/-- The checkpoint only after every retained record has authenticated. -/
def checkpoint (A : Authority p) (who : Caller) (key : ReaderKey) (pass : Bytes) :
    IO (Outcome (ReaderAnswer Checkpoint)) :=
  A.withReader who key pass fun _ b => pure (some (.ok b.stored))

/-- What one run of the reference reader's program has done so far. -/
private structure Trail extends Desk where
  decided : Option (Reader.Checkpoint × Reader.Decision) := none

private def Trail.afterChange (t : Trail) (limit : Nat) (change : Change) : Option Nat := do
  if !t.key.archive then return 0
  let used := t.used + Vault.archiveGrowth change
  guard (used ≤ limit)
  return used

/-- Interpret `Reader.Program`, the reference reader's own order of
effects, on a reader in the database. The request holds the gate, so
`take` succeeds. `check` is `Reader.receiveM`. `save` and `keep` are one
`saveReader` transaction each, for the decision that `check` returned,
and the stored result must agree with the verified checkpoint. `none`
stops the authority: a write was not confirmed, or the program asked for
a step that a request never takes. -/
private def perform (l : Live p) (key : ReaderKey) (b : Bench) (full : Bool)
    (trail : IO.Ref Trail) : Reader.Program Received → IO (Option (ReaderAnswer Reader.Decision))
  | .done (.decision d) => return some (.ok d)
  | .done _ => return none
  | .take next => perform l key b full trail (next true)
  | .read next => do perform l key b full trail (next (← trail.get).verified)
  | .check c r d next => do
    let result ← Reader.receiveM b.frame b.checks c r d
    trail.modify ({ · with decided := some result })
    perform l key b full trail (next result)
  | .save _ next => do
    let t ← trail.get
    let some (after, .accept kind entry) := t.decided | return none
    let kind : Backend.Advance := match kind with
      | .linked => .linked
      | .bridged => .bridged
      | .adopted => .adopted
    let change := Change.accept kind (signedOf entry) full
    let some used := t.afterChange b.limit change | return some .archiveLimit
    match ← l.vault.saveReader key t.stored change with
    | .saved saved =>
      unless agrees b.frame after saved false do return none
      trail.modify ({ · with stored := saved, used := used })
      perform l key b full trail (next true)
    | _ => return none
  | .keep e next => do
    let t ← trail.get
    let some first := t.verified.kept.find? (·.record == e.first) | return none
    let some second ← b.checks.endpoint e.second | return none
    let evidence : Backend.Conflict := ⟨signedOf first, signedOf ⟨e.second, second⟩, e.bridge.map Reader.pack⟩
    let change := Change.conflict evidence
    let some used := t.afterChange b.limit change | return some .archiveLimit
    match ← l.vault.saveReader key t.stored change with
    | .saved saved =>
      unless agrees b.frame t.verified saved false do return none
      trail.modify ({ · with stored := saved, used := used })
      perform l key b full trail (next true)
    | _ => return none
  | .restore _ _ => return none
  | .install c next => do
    trail.modify ({ · with verified := c })
    perform l key b full trail next
  | .release next => perform l key b full trail next

/-- One record for a reader, with the bridge and choices of the caller.
The service runs `Reader.Program.receive`, the program of the reference
reader: the decision is `Reader.receiveM`'s, an acceptance is stored
before the checkpoint moves, and a conflict is stored as evidence and
moves nothing. A budget refusal precedes the write and keeps the old desk. -/
def receive (A : Authority p) (who : Caller) (key : ReaderKey) (pass : Bytes)
    (record : Reader.Record) (delivery : Reader.Delivery) :
    IO (Outcome (ReaderAnswer Reader.Decision)) :=
  A.withReader who key pass fun l b => do
    let trail ← IO.mkRef ({ toDesk := b.toDesk } : Trail)
    A.desk.set none
    let program := Reader.Program.receive b.frame record delivery
    let some reply ← perform l key b delivery.requireFull trail program | return none
    A.desk.set (some (← trail.get).toDesk)
    return some reply

/-! The storage boundary of the readers, for the contract suite. The suite
hands in decisions of its own, which no reference reader made, and reads
the rows back as they are. No client request and no supervisor command
reaches these two. -/

/-- The stored checkpoint as its rows give it. Nothing is authenticated. -/
def stored (A : Authority p) (who : Caller) (key : ReaderKey) :
    IO (Outcome (Option Checkpoint)) :=
  A.request who fun l => do
    A.desk.set none
    some <$> l.vault.loadReader key

inductive Change' where
  | saved (version : Nat)
  | staleVersion
  | refused
  deriving DecidableEq, Repr

/-- A change on the version that the caller names. -/
def save (A : Authority p) (who : Caller) (key : ReaderKey) (expected : Nat) (change : Change) :
    IO (Outcome Change') :=
  A.request who fun l => do
    A.desk.set none
    let some c ← l.vault.loadReader key | return some .refused
    if expected != c.version then return some .staleVersion
    match ← l.vault.saveReader key c change with
    | .saved next => return some (.saved next.version)
    | .staleVersion => return some .staleVersion
    | .refused => return some .refused
    | .uncertain => return none

/-! The supervisor's commands. -/

/-- Provision a reader at genesis. Exclusive: an existing reader stays.
The token in the answer is the only one that opens this reader. -/
def createReader (A : Authority p) (key : ReaderKey) : IO Control := do
  unless ← A.gate.swap false do return .busy
  try
    match ← A.mode.get with
    | .retired => return .retired
    | .stopped => return .stopped
    | .live l =>
      let work : IO (Vault.Created × Bytes) := do
        let token ← random 32
        let some pin ← History.pin A.hashes A.publicKey key.app | return (.«exists», [])
        let genesis := (← History.initialHead (pin.domain A.hashes)).commitment
        return (← l.vault.createReader key genesis (← A.digest token), token)
      match ← work.toBaseIO with
      | .ok (.created, token) => return .reader token
      | .ok (.«exists», _) => return .refused
      | .ok (.uncertain, _) =>
        A.halt "reader creation was not confirmed"
        return .stopped
      | .error e =>
        A.halt (toString e)
        return .stopped
  finally
    A.gate.set true

/-- Give a reader a new token. From the commit on, the earlier token opens
nothing. The checkpoint stays as it is. -/
def rekeyReader (A : Authority p) (key : ReaderKey) : IO Control := do
  unless ← A.gate.swap false do return .busy
  try
    match ← A.mode.get with
    | .retired => return .retired
    | .stopped => return .stopped
    | .live l =>
      let work : IO (Vault.Rekeyed × Bytes) := do
        let token ← random 32
        return (← l.vault.rekeyReader key (← A.digest token), token)
      match ← work.toBaseIO with
      | .ok (.rekeyed, token) => return .reader token
      | .ok (.missing, _) => return .refused
      | .ok (.uncertain, _) =>
        A.halt "the new reader token was not confirmed"
        return .stopped
      | .error e =>
        A.halt (toString e)
        return .stopped
  finally
    A.gate.set true

/-- Start a new generation of the stored owner. Only from a stop, and only
when the supervisor asserts all four facts. The token in the answer is
the only credential that the new generation accepts. -/
def recover (A : Authority p) (facts : Evidence) : IO Control := do
  unless ← A.gate.swap false do return .refused
  try
    match recovery (← A.mode.get) facts with
    | .error .retired => return .retired
    | .error .stopped =>
      A.reason.set "recovery needs all four facts"
      return .stopped
    | .error _ => return .refused
    | .ok () => A.start .recover (← random 32)
  finally
    A.gate.set true

/-- Pass the root from exactly `expected` to `principal`. A request in
flight answers `busy`: the handoff waits until nothing is held.

The handoff commits on the session of the owner that hands over, which
must still show the state that this owner last acknowledged. It never
connects again. When that session is gone, or the commit is not
confirmed, the authority stops, and only a recovery with its four facts
starts it again. -/
def handoff (A : Authority p) (expected : Owner) (principal : Nat) : IO Control := do
  match admit true (← A.mode.get) Live.owner expected with
  | .error .retired => return .retired
  | .error _ => return .refused
  | .ok _ => pure ()
  unless ← A.gate.swap false do return .busy
  try
    match admit true (← A.mode.get) Live.owner expected with
    | .error .retired => return .retired
    | .error _ => return .refused
    | .ok l =>
      let some seed := A.seed | return .retired
      let work : IO (Option Bytes) := do
        let token ← random 32
        let credential ← A.digest token
        let some (owner, branch) ← l.vault.handoff expected principal credential | return none
        let built ← l.publisher.session.slots.get
        unless built.isEmpty do A.trees.set built
        A.serveOwner seed l.vault owner branch credential
        return some token
      match ← work.toBaseIO with
      | .ok none => return .refused
      | .ok (some token) =>
        let .live next ← A.mode.get | return .stopped
        return .owner next.owner token
      | .error e =>
        A.halt (toString e)
        return .stopped
  finally
    A.gate.set true

/-- Stop where the authority stands. -/
def stop (A : Authority p) : IO Control := do
  unless ← A.gate.swap false do return .busy
  try
    match ← A.mode.get with
    | .retired => return .retired
    | _ =>
      A.halt "stopped by the supervisor"
      return .stopped
  finally
    A.gate.set true

/-- Retire the root for good. From its first step on, this process starts
no owner generation again, whatever fails later.

1. The signer directory is rewritten without the seed. When that write is
   not confirmed the answer is `stopped` and `reason` says so: the
   directory may hold either image, and only opening it again tells which.
2. The database is told when it can be reached. Its flag is a mirror: the
   directory's record is the one that a restored database cannot undo.
   `reason` is empty when the row carries the mark. Asking again tries
   the mirror again. -/
def retire (A : Authority p) : IO Control := do
  unless ← A.gate.swap false do return .busy
  try
    A.retiring.set true
    match ← A.keep.retire.toBaseIO with
    | .error e =>
      A.halt "retirement"
      A.reason.set (s!"retirement was not confirmed in the signer directory: {e}. This " ++
        "process signs nothing more. Start the service again to see what the directory " ++
        "holds, then retire again.")
      let mode := (← A.mode.get).afterRetire false
      return if mode matches .retired then .retired else .stopped
    | .ok () =>
      let mirror : IO Bool := do
        match ← A.mode.get with
        | .live l => retireRoot l.vault.db A.rootId
        | _ =>
          let db ← A.connect
          try retireRoot db A.rootId finally db.close
      let told ← mirror.toBaseIO
      A.halt "retired"
      A.mode.set ((← A.mode.get).afterRetire true)
      A.reason.set <| match told with
        | .ok true => ""
        | .ok false => "the database has no such root"
        | .error e => s!"the database was not told: {e}"
      return .retired
  finally
    A.gate.set true

/-- Assemble an authority from a signer directory. It starts stopped. -/
private def assemble (hashes : Hashes IO) (connect : IO Db) (probe : Probe) (keep : Keep)
    (p : Profile) (trees : List (V3.SlotKeys p)) (rootId : Bytes) : IO (Authority p) := do
  let mode : Mode p := onOpen keep.identity.seed.isSome
  -- A retired directory does not record whether the database was told.
  let reason := if keep.identity.seed.isSome then ""
    else "the database was not asked since this start: send retire to confirm its mark"
  return ⟨hashes, connect, probe, keep, keep.identity.seed, keep.identity.publicKey, rootId,
    ← IO.mkRef true, ← IO.mkRef mode, ← IO.mkRef trees, ← IO.mkRef none, defaultArchiveBytes, ← IO.mkRef reason,
    ← IO.mkRef false⟩

/-- Create a signer directory with a fresh seed and its root in the
database, owned by `principal` at generation zero, and go live. Only the
process that made the root serves generation zero. Every later start is
a recovery. -/
def create (hashes : Hashes IO) (connect : IO Db) (probe : Probe) (path : String)
    (p : Profile) (principal : Nat) : IO (Authority p × Control) := do
  let built ← IO.mkRef none
  let keep ← Keep.create hashes path p probe.freshSeed fun seed => do
    let (keys, publicKey, rootId) ← rootKeys hashes probe p seed
    built.set (some (keys, rootId))
    return publicKey
  unused path do
    let (keys, rootId) ← requireSome (← built.get) "key generation"
    let A ← assemble hashes connect probe keep p [keys] rootId
    let token ← random 32
    let db ← connect
    try
      prepare db rootId
      unless ← createRoot db p rootId A.publicKey keep.identity.service (← A.digest token)
          principal do
        throw <| IO.userError "the root exists"
    finally
      db.close
    return (A, ← A.start .created token)

/-- Open a signer directory. The stored public key must be the one that
its seed gives. A retired directory opens retired. -/
def load (hashes : Hashes IO) (connect : IO Db) (probe : Probe) (path : String) :
    IO ((p : Profile) × Authority p) := do
  let keep ← Keep.open hashes path
  let p := keep.identity.profile
  match keep.identity.seed with
  | none =>
    let key ← requireSome (TrustedKey.decode keep.identity.publicKey) "stored public key"
    unless key.profile == p do throw <| IO.userError "stored profile"
    let rootId := ofArray (← V3.rootId hashes keep.identity.publicKey).val
    return ⟨p, ← assemble hashes connect probe keep p [] rootId⟩
  | some seed =>
    let (keys, publicKey, rootId) ← rootKeys hashes probe p seed
    unless publicKey == keep.identity.publicKey do
      throw <| IO.userError "the seed does not give the stored public key"
    return ⟨p, ← assemble hashes connect probe keep p [keys] rootId⟩

end Authority
end Cylor.Service
