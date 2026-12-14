/-
The protected state of one root on a PostgreSQL 17 primary. Each change
is one transaction: lock the root row, match the owner generation and the
state version, check the rows that the change touches, write exactly
those, read them back and advance the version. Nothing here signs or
decides. The signer machine, the publisher and the reader rules do.
-/
import Pg
import CylorHistory
import Cylor.ServicePorts

namespace Cylor.Postgres

open Cylor.Pg Cylor.Host Cylor.Wire Cylor.Crypto
open Cylor.HistoryIO (requireSome)
open Allocator (Branch)
open Publisher (Row View)
open Backend (Owner ReaderKey Signed Conflict Checkpoint Change)

private def fail (message : String) : IO α := throw <| IO.userError s!"postgres: {message}"

/-- The session's advisory lock key: the first four bytes of the root
identifier as a signed 32-bit number. Two roots with the same key only
refuse to run side by side. -/
private def lockKey (rootId : Bytes) : String :=
  let n := value (rootId.take 4)
  if n < 2 ^ 31 then toString n else "-" ++ toString (2 ^ 32 - n)

/-- What the service requires before it trusts an answer of this session:
PostgreSQL 17, a primary, flushed commits, logged tables of the expected
schema, and no other session that works on this root. Storage that honors
a flush stays an assumption about the machine. -/
def prepare (db : Db) (rootId : Bytes) : IO Unit := do
  for sql in ["SET search_path TO pg_catalog", "SET synchronous_commit TO on",
      "SET lock_timeout TO '10s'", "SET statement_timeout TO '60s'",
      "SET client_min_messages TO warning"] do
    discard <| db.exec sql #[]
  let row ← db.one ("SELECT current_setting('server_version_num'), pg_is_in_recovery()::text, " ++
    "current_setting('fsync'), current_setting('full_page_writes'), " ++
    "current_setting('synchronous_commit'), current_setting('default_transaction_read_only')") #[]
  let version ← cellNat row 0
  unless 170000 ≤ version ∧ version < 180000 do fail "the server is not PostgreSQL 17"
  if ← cellFlag row 1 then fail "the server is in recovery, not a primary"
  unless (← cell row 2) == "on" do fail "fsync is off"
  unless (← cell row 3) == "on" do fail "full_page_writes is off"
  unless (← cell row 4) == "on" do fail "synchronous_commit is not on"
  unless (← cell row 5) == "off" do fail "the session is read-only"
  unless (← cellNat (← db.one "SELECT schema_version::text FROM cylor.meta" #[]) 0) == 1 do
    fail "unknown schema version"
  let unlogged ← db.one ("SELECT count(*)::text FROM pg_class c JOIN pg_namespace n " ++
    "ON n.oid = c.relnamespace WHERE n.nspname = 'cylor' AND c.relkind = 'r' " ++
    "AND c.relpersistence <> 'p'") #[]
  unless (← cellNat unlogged 0) == 0 do fail "a table is not logged"
  -- A session that has just closed gives its lock back a moment later.
  let mut locked := false
  for _ in [:40] do
    let row ← db.one "SELECT pg_try_advisory_lock(1129270354, $1::integer)::text"
      #[some (lockKey rootId)]
    locked ← cellFlag row 0
    if locked then break
    IO.sleep 50
  unless locked do fail "another session works on this root"

/-! The root row. -/

structure RootRow where
  owner : Owner
  version : Nat
  retired : Bool
  publicKey : Bytes
  service : Bytes
  credential : Bytes
  profile : Nat
  revision : Nat

private def rootQuery (lock : Bool) : String :=
  "SELECT principal::text, generation::text, version::text, retired::text, " ++
  "encode(public_key, 'hex'), encode(service, 'hex'), encode(credential, 'hex'), " ++
  "profile::text, revision::text " ++
  "FROM cylor.root WHERE root_id = decode($1, 'hex')" ++ (if lock then " FOR UPDATE" else "")

/-- The root row, locked until the transaction ends when `lock` is set. -/
def readRoot (db : Db) (rootId : Bytes) (lock : Bool) : IO RootRow := do
  let row ← db.one (rootQuery lock) #[hex rootId]
  return ⟨⟨← cellNat row 0, ← cellNat row 1⟩, ← cellNat row 2, ← cellFlag row 3,
    ← cellBytes row 4, ← cellBytes row 5, ← cellBytes row 6, ← cellNat row 7, ← cellNat row 8⟩

/-- Exclusive creation of a root at generation zero with an empty branch.
`false` when the root exists. Nothing is ever initialized again. -/
def createRoot (db : Db) (profile : Profile) (rootId publicKey service credential : Bytes)
    (principal : Nat) : IO Bool :=
  db.transaction do
    let made ← db.exec ("INSERT INTO cylor.root (root_id, public_key, profile, revision, " ++
      "service, principal, generation, credential, version) VALUES (decode($1, 'hex'), " ++
      "decode($2, 'hex'), $3::integer, 2, decode($4, 'hex'), $5::cylor.nat, 0, " ++
      "decode($6, 'hex'), 0) ON CONFLICT (root_id) DO NOTHING RETURNING 1")
      #[hex rootId, hex publicKey, nat profile.toByte.val, hex service, nat principal,
        hex credential]
    if made.size != 1 then return .abort false
    db.change 1 ("INSERT INTO cylor.branch (root_id, level, next_position) " ++
      "VALUES (decode($1, 'hex'), 0, 0) RETURNING 1") #[hex rootId]
    return .commit true

/-- Mark the root retired. The database then refuses every later change of
its rows. `true` when the row carries the mark, from this call or an
earlier one. `false` when the database has no such root. The signer's own
record of retirement is the one that counts. This is its mirror. -/
def retireRoot (db : Db) (rootId : Bytes) : IO Bool :=
  db.transaction do
    let rows ← db.exec ("SELECT retired::text FROM cylor.root WHERE root_id = " ++
      "decode($1, 'hex') FOR UPDATE") #[hex rootId]
    let [row] := rows.toList | return .abort false
    if ← cellFlag row 0 then return .abort true
    db.change 1 ("UPDATE cylor.root SET retired = true, version = version + 1 " ++
      "WHERE root_id = decode($1, 'hex') AND NOT retired RETURNING 1") #[hex rootId]
    return .commit true

/-! The branch, one row per active slot. -/

/-- The next position of a slot and the certificate that opens it. -/
abbrev Level := Nat × Option Bytes

def levels : Option Bytes → Branch → List Level
  | cert, .next n => [(n, cert)]
  | cert, .active i c child => (i + 1, cert) :: levels (some c) child

private def branchOf (p : Profile) : Nat → List Level → Option Branch
  | 0, _ => none
  | _ + 1, [(n, _)] => if n ≤ p.width then some (.next n) else none
  | depth + 1, (n, _) :: (m, some cert) :: rest => do
    guard (0 < n ∧ n ≤ p.width)
    let child ← (childRecord p).decode cert
    guard (child.position + 1 = n)
    return .active child.position cert (← branchOf p depth ((m, some cert) :: rest))
  | _, _ => none

/-- Rows are a branch when the root slot has no certificate, every deeper
slot has one that decodes under the profile and names the parent position
just before the parent's counter, and no counter passes the width. -/
def decodeBranch (p : Profile) (rows : List Level) : Option Branch :=
  match rows with
  | (_, none) :: _ => branchOf p p.depth rows
  | _ => none

def readBranch (db : Db) (p : Profile) (rootId : Bytes) : IO Branch := do
  -- `b.level` is the integer column. A bare `level` would name the text
  -- of the output column, and text puts 10 before 2.
  let rows ← db.exec ("SELECT b.level::text, b.next_position::text, " ++
    "encode(b.certificate, 'hex') FROM cylor.branch b WHERE b.root_id = decode($1, 'hex') " ++
    "ORDER BY b.level ASC") #[hex rootId]
  let mut found : List Level := []
  for row in rows do
    unless (← cellNat row 0) == found.length do fail "branch levels"
    found := found ++ [(← cellNat row 1, ← cellBytes? row 2)]
  requireSome (decodeBranch p found) "postgres: stored branch"

/-- Write the one change that leads from `expected` to `next`. A burn
moves one counter by one and drops the slots below it. An installation
adds one slot at position zero. Anything else is refused. -/
private def writeBranch (db : Db) (rootId : Bytes) (expected next : Branch) : IO Unit := do
  let old := levels none expected
  let new := levels none next
  let same := ((old.zip new).takeWhile fun (a, b) => a == b).length
  let root := hex rootId
  match old.drop same, new.drop same with
  | (n, cert) :: deeper, [(m, kept)] =>
    unless cert == kept && m == n + 1 do fail "not a burn"
    db.change 1 ("UPDATE cylor.branch SET next_position = $3::integer WHERE root_id = " ++
      "decode($1, 'hex') AND level = $2::integer AND next_position = $4::integer RETURNING 1")
      #[root, nat same, nat m, nat n]
    db.change deeper.length ("DELETE FROM cylor.branch WHERE root_id = decode($1, 'hex') " ++
      "AND level > $2::integer RETURNING 1") #[root, nat same]
  | [], [(0, some cert)] =>
    db.change 1 ("INSERT INTO cylor.branch (root_id, level, next_position, certificate) " ++
      "VALUES (decode($1, 'hex'), $2::integer, 0, decode($3, 'hex')) RETURNING 1")
      #[root, nat same, hex cert]
  | _, _ => fail "not a burn or an installation"

/-! One session of one owner generation. -/

/-- Why an owner cannot start. -/
inductive Refusal where
  /-- Not the expected owner, or not a root that was just created. -/
  | refused
  | retired
  /-- The stored key or service is not the one of this signer directory. -/
  | identity
  /-- The database holds an older state than this signer has recorded. -/
  | behind
  /-- The stored application rows contradict each other. -/
  | inconsistent
  deriving DecidableEq, Repr

/-- How a new session starts an owner generation. A handoff is not one of
them: it runs on the session of the owner that hands over. -/
inductive Intent where
  /-- By the process that has just created the root. Nothing is written. -/
  | created
  /-- A new generation of the stored owner. -/
  | recover

/-- What a new owner brings: the pins of its signer directory, the highest
owner generation and state version that directory has recorded, and the
digest of the token that its generation will accept. -/
structure Opening where
  intent : Intent
  publicKey : Bytes
  service : Bytes
  generation : Nat
  floor : Nat
  credential : Bytes

structure Vault where
  db : Db
  profile : Profile
  rootId : Bytes
  generation : IO.Ref Nat
  /-- The state version after the last acknowledged commit of this session. -/
  version : IO.Ref Nat
  /-- What else the root row must show for this session: the principal, the
  public key, the service identity and the digest of the owner's token. -/
  pins : IO.Ref (Nat × Bytes × Bytes × Bytes)
  /-- Record an acknowledged generation and version outside the database.
  A write is acknowledged to the signer only after this returns. -/
  note : Nat → Nat → IO Unit
  /-- Rows that this session appended. -/
  appended : IO.Ref Nat
  /-- The last failure, for the operator. -/
  trouble : IO.Ref (Option String)

namespace Vault

def create (db : Db) (profile : Profile) (rootId : Bytes) (note : Nat → Nat → IO Unit) :
    IO Vault := do
  return ⟨db, profile, rootId, ← IO.mkRef 0, ← IO.mkRef 0, ← IO.mkRef (0, [], [], []), note,
    ← IO.mkRef 0, ← IO.mkRef none⟩

private def uncertain (v : Vault) (e : IO.Error) (answer : α) : IO α := do
  v.trouble.set (some (toString e))
  return answer

/-- Whether the row is the one that this session last acknowledged: the
identity of the root, the owner with its generation and token digest, and
the state version. -/
private def current (v : Vault) (row : RootRow) : IO Bool := do
  let (principal, publicKey, service, credential) ← v.pins.get
  return !row.retired && row.profile == v.profile.toByte.val && row.revision == 2 &&
    row.publicKey == publicKey && row.service == service &&
    row.owner == (⟨principal, ← v.generation.get⟩ : Owner) && row.credential == credential &&
    row.version == (← v.version.get)

/-- Inside a transaction, after its other writes. -/
private def advance (v : Vault) (row : RootRow) : IO Unit :=
  v.db.change 1 ("UPDATE cylor.root SET version = version + 1 WHERE root_id = decode($1, 'hex') " ++
    "AND generation = $2::cylor.nat AND version = $3::cylor.nat AND NOT retired RETURNING 1")
    #[hex v.rootId, nat row.owner.generation, nat row.version]

/-- After the server acknowledged a commit. -/
private def acknowledged (v : Vault) : IO Unit := do
  let version := (← v.version.get) + 1
  v.note (← v.generation.get) version
  v.version.set version

/-- Every application's count and head must be those of its rows. -/
private def consistent (v : Vault) : IO Bool := do
  let row ← v.db.one ("SELECT count(*)::text FROM cylor.application a WHERE a.root_id = " ++
    "decode($1, 'hex') AND (a.count <> (SELECT count(*) FROM cylor.publication p WHERE " ++
    "p.app_id = a.app_id) OR a.head IS DISTINCT FROM (SELECT p.commitment FROM " ++
    "cylor.publication p WHERE p.app_id = a.app_id ORDER BY p.k DESC LIMIT 1))") #[hex v.rootId]
  return (← cellNat row 0) == 0

/-- Inside a transaction: the next owner generation, for `principal`. -/
private def rotate (v : Vault) (row : RootRow) (principal : Nat) (credential : Bytes) : IO Unit :=
  v.db.change 1 ("UPDATE cylor.root SET principal = $2::cylor.nat, generation = " ++
    "generation + 1, credential = decode($3, 'hex'), version = version + 1 WHERE " ++
    "root_id = decode($1, 'hex') AND generation = $4::cylor.nat AND version = " ++
    "$5::cylor.nat AND NOT retired RETURNING 1")
    #[hex v.rootId, nat principal, hex credential, nat row.owner.generation, nat row.version]

/-- Start an owner generation on a new session. A recovery changes the
generation and its credential in one transaction and fences every earlier
generation. -/
def acquire (v : Vault) (o : Opening) : IO (Except Refusal (Owner × Branch)) := do
  let result ← v.db.transaction (α := Except Refusal (Owner × Nat × Branch)) do
    let row ← readRoot v.db v.rootId true
    if row.retired then return .abort (.error Refusal.retired)
    if row.publicKey != o.publicKey || row.service != o.service ||
        row.profile != v.profile.toByte.val || row.revision != 2 then
      return .abort (.error .identity)
    -- Both were acknowledged by the database before the directory recorded them.
    if row.version < o.floor || row.owner.generation < o.generation then
      return .abort (.error .behind)
    let branch ← readBranch v.db v.profile v.rootId
    unless ← v.consistent do return .abort (.error .inconsistent)
    match o.intent with
    | .created =>
      if row.owner.generation != 0 || row.version != 0 || branch != .next 0 ||
          row.credential != o.credential then return .abort (.error .refused)
      return .abort (.ok (row.owner, 0, branch))
    | .recover =>
      v.rotate row row.owner.principal o.credential
      return .commit (.ok (Service.successor row.owner row.owner.principal, row.version + 1,
        branch))
  match result with
  | .error refusal => return .error refusal
  | .ok (owner, version, branch) =>
    v.note owner.generation version
    v.generation.set owner.generation
    v.version.set version
    v.pins.set (owner.principal, o.publicKey, o.service, o.credential)
    return .ok (owner, branch)

/-- Pass the root to `principal`, on the session of the owner that hands
over. The row must be exactly the one that this session last
acknowledged, so a session that was lost or a state that moved makes
this throw, and the caller then stops. `none` when `expected` is not this
session's owner. Nothing connects again here. -/
def handoff (v : Vault) (expected : Owner) (principal : Nat) (credential : Bytes) :
    IO (Option (Owner × Branch)) := do
  let (held, _, _, _) ← v.pins.get
  if expected != (⟨held, ← v.generation.get⟩ : Owner) then return none
  let out ← v.db.transaction do
    let row ← readRoot v.db v.rootId true
    unless ← v.current row do fail "the root row is not the one this session holds"
    let branch ← readBranch v.db v.profile v.rootId
    unless ← v.consistent do fail "the stored applications contradict each other"
    v.rotate row principal credential
    return .commit (Service.successor row.owner principal, row.version + 1, branch)
  let (owner, version, branch) := out
  v.note owner.generation version
  v.generation.set owner.generation
  v.version.set version
  v.pins.modify fun (_, publicKey, service, _) => (principal, publicKey, service, credential)
  return some (owner, branch)

/-- Replace `expected` by `next` for this generation, as `Host.Store.commit`. -/
def commit (v : Vault) (generation : Nat) (expected next : Branch) : IO Ack := do
  try
    let ack ← v.db.transaction do
      let row ← readRoot v.db v.rootId true
      if row.retired || row.owner.generation != generation ||
          generation != (← v.generation.get) then return .abort Ack.fenced
      if row.version != (← v.version.get) then return .abort .uncertain
      unless ← v.current row do fail "the root row is not the one this session holds"
      if (← readBranch v.db v.profile v.rootId) != expected then return .abort .uncertain
      writeBranch v.db v.rootId expected next
      unless (← readBranch v.db v.profile v.rootId) == next do fail "branch after write"
      v.advance row
      return .commit .acknowledged
    if ack == .acknowledged then v.acknowledged
    return ack
  catch e => v.uncertain e .uncertain

/-- Whether this generation still owns the root. Asked just before XMSS. -/
def owns (v : Vault) (generation : Nat) : IO Bool := do
  let row ← readRoot v.db v.rootId false
  return generation == (← v.generation.get) && (← v.current row)

/-- The store of the signer. Its owner generation was started by `acquire`. -/
def store (v : Vault) (owner : Owner) (publicKey : Bytes) (branch : Branch) : IO Store := do
  let fresh ← IO.mkRef true
  return {
    create := fun _ => pure false
    acquire := do
      unless ← fresh.swap false do return none
      return some ⟨owner.generation, publicKey, branch⟩
    owns := v.owns
    commit := v.commit }

/-! The publication archive. -/

/-- The surrogate key, the number of rows and the head of an application. -/
private def application (v : Vault) (app : Bytes) : IO (Option (String × Nat × Option Bytes)) := do
  let rows ← v.db.exec ("SELECT app_id::text, count::text, encode(head, 'hex') FROM " ++
    "cylor.application WHERE root_id = decode($1, 'hex') AND sha256(app) = " ++
    "sha256(decode($2, 'hex')) AND app = decode($2, 'hex')") #[hex v.rootId, hex app]
  match rows.toList with
  | [] => return none
  | [row] => return some (← cell row 0, ← cellNat row 1, ← cellBytes? row 2)
  | _ => fail "two rows for one application"

/-- A stored row must decode under the profile and agree with its key. -/
private def row (v : Vault) (id : String) (k : Nat) : IO (Option Row) := do
  if k ≥ 2 ^ 384 then return none
  let rows ← v.db.exec ("SELECT encode(before, 'hex'), encode(commitment, 'hex'), " ++
    "encode(package, 'hex'), encode(skip, 'hex') FROM cylor.publication WHERE " ++
    "app_id = $1::bigint AND k = decode($2, 'hex')") #[some id, hex (be 48 k)]
  match rows.toList with
  | [] => return none
  | [found] =>
    let before ← cellBytes found 0
    let commitment ← cellBytes found 1
    let package ← cellBytes found 2
    let skip ← cellBytes found 3
    let p := v.profile
    let parsed : Option Row := do
      let pkg ← (historyPackage p).decode package
      let entry ← (skipEntry p).decode skip
      guard (pkg.index == k && pkg.before == before && pkg.sig.address == entry.address &&
        commitment.length == 64)
      return ⟨k, before, (signature p).put pkg.sig, entry.address, entry.digest, commitment⟩
    some <$> requireSome parsed "postgres: stored record"
  | _ => fail "two rows for one record"

/-- As `Host.Ledger.view`. An owner that the database no longer shows as
current reads nothing. -/
def view (v : Vault) (app : Bytes) (k : Nat) : IO View := do
  unless ← v.current (← readRoot v.db v.rootId false) do fail "the root has moved on"
  match ← v.application app with
  | none => return ⟨0, none, none⟩
  | some (id, count, _) =>
    let found ← if k < count then v.row id k else pure none
    let last ← if count == 0 then pure none else v.row id (count - 1)
    if (k < count && found.isNone) || (count > 0 && last.isNone) then fail "missing record"
    return ⟨count, found, last⟩

/-- As `Host.Ledger.append`. -/
def append (v : Vault) (generation : Nat) (app : Bytes) (r : Row) : IO Ack := do
  try
    let ack ← v.db.transaction do
      let root ← readRoot v.db v.rootId true
      if root.retired || root.owner.generation != generation ||
          generation != (← v.generation.get) then return .abort Ack.fenced
      if root.version != (← v.version.get) then return .abort .uncertain
      unless ← v.current root do fail "the root row is not the one this session holds"
      let (id, count, head) ← match ← v.application app with
        | some found => pure found
        | none => do
          let made ← v.db.one ("INSERT INTO cylor.application (root_id, app) VALUES " ++
            "(decode($1, 'hex'), decode($2, 'hex')) RETURNING app_id::text") #[hex v.rootId, hex app]
          pure (← cell made 0, 0, none)
      if count != r.k || (head.isSome && head != some r.before) then return .abort .uncertain
      v.db.change 1 ("INSERT INTO cylor.publication (app_id, k, before, commitment, package, " ++
        "skip) VALUES ($1::bigint, decode($2, 'hex'), decode($3, 'hex'), decode($4, 'hex'), " ++
        "decode($5, 'hex'), decode($6, 'hex')) RETURNING 1")
        #[some id, hex (be 48 r.k), hex r.before, hex r.commitment, hex r.package, hex r.skip]
      v.db.change 1 ("UPDATE cylor.application SET count = count + 1, head = decode($3, 'hex') " ++
        "WHERE app_id = $1::bigint AND count = $2::cylor.nat RETURNING 1")
        #[some id, nat r.k, hex r.commitment]
      let stored ← v.row id r.k
      unless stored.map (fun s => (s.pair, s.commitment)) == some (r.pair, r.commitment) do
        fail "record after write"
      v.advance root
      return .commit .acknowledged
    if ack == .acknowledged then
      v.acknowledged
      v.appended.modify (· + 1)
    return ack
  catch e => v.uncertain e .uncertain

def ledger (v : Vault) : Ledger := ⟨v.view, v.append⟩

/-! Reader checkpoints. One version covers the checkpoint and its evidence. -/

private def payload (r : Array (Option String)) (i : Nat) : IO Reader.Payload := do
  return ⟨← requireSome (unhexPacked (← cell r i)) "postgres: expected hex"⟩

private def signed (r : Array (Option String)) (i : Nat) : IO Signed := do
  return ⟨← cellNat r i, ← cellNat r (i + 1), ← cellBytes r (i + 2),
    ⟨← payload r (i + 3), ← payload r (i + 4)⟩⟩

private def signedParams (s : Signed) : Array (Option String) :=
  #[nat s.k, nat s.ordinal, hex s.commitment, some (hexPacked s.record.packedDocument.data),
    some (hexPacked s.record.packedPackage.data)]

private def signedColumns (pre : String) : String :=
  s!"{pre}k::text, {pre}ordinal::text, encode({pre}commitment, 'hex'), " ++
  s!"encode({pre}document, 'hex'), encode({pre}package, 'hex')"

private def conflictColumns : String :=
  signedColumns "first_" ++ ", " ++ signedColumns "second_" ++ ", encode(bridge, 'hex')"

private def conflict (r : Array (Option String)) : IO Conflict := do
  let bridge ← requireSome r[10]? "postgres: missing bridge column"
  return ⟨← signed r 0, ← signed r 5, ← bridge.mapM fun _ => payload r 10⟩

/-- The one row of a reader: its checkpoint without the evidence rows, and
the digest of the token that its requests must carry. -/
structure ReaderHead where
  version : Nat
  count : Nat
  commitment : Bytes
  lastOrdinal : Option Nat
  adopted : Option Nat
  credential : Bytes
  /-- How many records, gaps and conflicts the reader keeps. -/
  records : Nat
  gaps : Nat
  conflicts : Nat

/-- The head is the one of this checkpoint. -/
def ReaderHead.shows (h : ReaderHead) (c : Checkpoint) : Bool :=
  h.version == c.version && h.count == c.count && h.commitment == c.commitment &&
    h.lastOrdinal == c.lastOrdinal && h.adopted == c.adopted

private def readerScope (v : Vault) (key : ReaderKey) : Array (Option String) :=
  #[hex v.rootId, nat key.reader]

private def readerWhere := " WHERE root_id = decode($1, 'hex') AND reader_id = $2::cylor.nat"

/-- The row of a reader, when every pin of the key matches. -/
private def head (v : Vault) (key : ReaderKey) (lock : Bool) : IO (Option ReaderHead) := do
  if key.root != v.rootId || key.revision != 2 then return none
  let rows ← v.db.exec ("SELECT encode(app, 'hex'), archive::text, version::text, count::text, " ++
    "encode(commitment, 'hex'), last_ordinal::text, adopted::text, encode(credential, 'hex'), " ++
    "records::text, gaps::text, conflicts::text " ++
    "FROM cylor.reader" ++ readerWhere ++ (if lock then " FOR UPDATE" else "")) (v.readerScope key)
  let [row] := rows.toList | return none
  let stored : ReaderKey := ⟨key.reader, v.rootId, ← cellBytes row 0, 2, ← cellFlag row 1⟩
  unless Service.pinned key stored do return none
  return some ⟨← cellNat row 2, ← cellNat row 3, ← cellBytes row 4, ← cellNat? row 5,
    ← cellNat? row 6, ← cellBytes row 7, ← cellNat row 8, ← cellNat row 9, ← cellNat row 10⟩

/-- The gaps that accepted indexes, oldest first, leave from `next` on.
`none` when an index goes back. A loop, so that a long archive needs no
stack. -/
private def gapsFrom (next : Nat) (ks : List Nat) (found : List (Nat × Nat) := []) :
    Option (List (Nat × Nat)) :=
  match ks with
  | [] => some found.reverse
  | k :: ks =>
    if k < next then none
    else gapsFrom (k + 1) ks (if next < k then (next, k) :: found else found)

/-- Gaps in order, each inside `[from, last]`, none touching the next. -/
private def gapsWithin : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => true
  | start, last, (a, b) :: rest => start ≤ a && a < b && b ≤ last && gapsWithin (b + 1) last rest

/-- Whether `Backend.update` can have produced this checkpoint.

Every accepted record and every conflict adds one version. An accepted
record moves the count past itself and past what it skipped: nothing when
linked, its gap when bridged, the indexes below it when adopted. So the
versions and the skipped indexes always balance the count and the
conflicts. A lost adoption mark or a lost gap breaks that balance.

An archive keeps every accepted record, so their indexes also fix where
each gap lies. A compact reader keeps one record: the balance, the order
and the bounds of its coverage are checked, and where each gap lies is
taken as stored. -/
def coherent (archive : Bool) (c : Checkpoint) : Bool :=
  let skipped := (c.gaps.map fun (a, b) => b - a).foldl (· + ·) (c.adopted.getD 0)
  let balanced := c.version + skipped == c.count + c.conflicts.length
  if !balanced then false
  else if archive then
    let ks := c.retained.reverse.map (·.k)
    match gapsFrom 0 ks with
    | none => false
    | some all =>
      c.version == c.retained.length + c.conflicts.length &&
        c.count == (ks.getLast?.map (· + 1)).getD 0 &&
        (match c.adopted with
          | none => c.gaps == all
          | some a => 0 < a && ks.head? == some a && c.gaps == all.drop 1)
  else
    match c.retained with
    | [] => c.count == 0 && c.adopted.isNone && c.gaps.isEmpty
    | [r] => c.count == r.k + 1 && (c.adopted.all fun a => 0 < a && a ≤ r.k) &&
        gapsWithin ((c.adopted.map (· + 1)).getD 0) r.k c.gaps
    | _ => false

private def pairBytes : Nat := 2 * 48

/-- The largest charge in each variable-width table, measured in the
same snapshot as its cursor. A conflict is one indivisible row. -/
private structure Largest where
  record : Nat
  conflict : Nat

/-- For an archive, fetch at most 16 rows and at most 1 MiB of charged
bytes at once. A row larger than that travels alone. Rollback closes
the cursor on a failed fetch or decode. -/
private def readRows (v : Vault) (largest : Option Nat) (sql : String) (params : Array (Option String))
    (decode : Array (Option String) → IO α) : IO (List α) := do
  let some size := largest | return ← (← v.db.exec sql params).toList.mapM decode
  discard <| v.db.exec ("DECLARE cylor_kept NO SCROLL CURSOR FOR " ++ sql) params
  let batch := max 1 (min 16 (1048576 / max 1 size))
  let mut result := []
  repeat
    let rows ← v.db.exec s!"FETCH FORWARD {batch} FROM cylor_kept" #[]
    for row in rows do
      result := (← decode row) :: result
    if rows.size < batch then break
  discard <| v.db.exec "CLOSE cylor_kept" #[]
  return result.reverse

/-- The whole checkpoint of a reader, with every evidence row. The rows
must be as many as the reader's own row counts, and the coverage must be
one that the kept records allow. A lost gap, record, conflict or adoption
mark is an error here and never a checkpoint that claims more. -/
private def checkpoint (v : Vault) (key : ReaderKey) (largest : Option Largest) :
    IO (Option Checkpoint) := do
  let some h ← v.head key false | return none
  let scope := v.readerScope key
  let gaps ← v.readRows (largest.map fun _ => pairBytes)
    ("SELECT first_index::text, end_index::text FROM cylor.reader_gap" ++
    readerWhere ++ " ORDER BY seq ASC") scope fun r => do
      return (← cellNat r 0, ← cellNat r 1)
  let retained ← v.readRows (largest.map (·.record))
    ("SELECT " ++ signedColumns "" ++ " FROM cylor.reader_record" ++
    readerWhere ++ " ORDER BY seq DESC") scope (signed · 0)
  let conflicts ← v.readRows (largest.map (·.conflict))
    ("SELECT " ++ conflictColumns ++ " FROM cylor.reader_conflict" ++
    readerWhere ++ " ORDER BY seq DESC") scope conflict
  unless retained.length == h.records && gaps.length == h.gaps &&
      conflicts.length == h.conflicts do fail "the rows of a reader do not match their counts"
  let c : Checkpoint :=
    ⟨h.version, h.count, h.commitment, h.lastOrdinal, h.adopted, gaps, retained, conflicts⟩
  unless coherent key.archive c do fail "the coverage of a reader contradicts its records"
  return some c

/-- The row of a reader alone: one short read. `none` when a pin of the
key does not match. -/
def readerHead (v : Vault) (key : ReaderKey) : IO (Option ReaderHead) := do
  unless ← v.current (← readRoot v.db v.rootId false) do fail "the root has moved on"
  v.head key false

/-- The whole checkpoint with every row that the reader keeps. `none`
when a pin of the key does not match. -/
def loadReader (v : Vault) (key : ReaderKey) : IO (Option Checkpoint) := do
  unless ← v.current (← readRoot v.db v.rootId false) do fail "the root has moved on"
  v.checkpoint key none

/-! Archive admission. Charge each index or ordinal at the history index
width. A gap has two indexes. Each signed record has an index, an ordinal
and three byte strings. Evidence keeps both records and any bridge. -/

private def signedBytes (s : Signed) : Nat :=
  pairBytes + s.commitment.length + s.record.packedDocument.data.size +
    s.record.packedPackage.data.size

/-- Additional bytes retained by an archive if this change commits. -/
def archiveGrowth : Change → Nat
  | .accept kind s _ => signedBytes s + if kind == .bridged then pairBytes else 0
  | .conflict e => signedBytes e.first + signedBytes e.second + (e.bridge.map (·.data.size)).getD 0

/-- Match `archiveGrowth` over the actual rows, including existing databases.
Only the total and two maxima cross the socket. The server measures
binary lengths before any conversion to hex. -/
private def archiveBytes (v : Vault) (key : ReaderKey) : IO (Nat × Largest) := do
  let record (pre : String) :=
    s!"{pairBytes}::bigint + octet_length({pre}commitment) + " ++
      s!"octet_length({pre}document) + octet_length({pre}package)"
  let sizes (table charge : String) :=
    "(SELECT coalesce(sum(n), 0) AS used, coalesce(max(n), 0) AS largest FROM " ++
      s!"(SELECT {charge} AS n FROM cylor.{table}" ++ readerWhere ++ ") AS rows) "
  let evidence := record "first_" ++ " + " ++ record "second_" ++
    " + coalesce(octet_length(bridge), 0)"
  let sql := s!"SELECT (r.used + e.used + (SELECT coalesce(sum({pairBytes}), 0) " ++
    "FROM cylor.reader_gap" ++ readerWhere ++ "))::text, r.largest::text, e.largest::text FROM " ++
    sizes "reader_record" (record "") ++ "r CROSS JOIN " ++ sizes "reader_conflict" evidence ++ "e"
  let row ← v.db.one sql (v.readerScope key)
  return (← cellNat row 0, ⟨← cellNat row 1, ← cellNat row 2⟩)

/-- Measure and fetch in one read-only snapshot. `none` is an ordinary
budget refusal. End the read with ROLLBACK in either case, so no write
acknowledgement is involved. The caller already checked the reader token. -/
def loadArchive (v : Vault) (key : ReaderKey) (limit : Nat) :
    IO (Option (Checkpoint × Nat)) :=
  v.db.transaction do
    discard <| v.db.exec "SET TRANSACTION ISOLATION LEVEL REPEATABLE READ, READ ONLY" #[]
    unless ← v.current (← readRoot v.db v.rootId false) do fail "the root has moved on"
    let (used, largest) ← v.archiveBytes key
    if used > limit then return .abort none
    let some c ← v.checkpoint key (some largest) | fail "archive disappeared during open"
    return .abort (some (c, used))

inductive Created where
  | created | «exists» | uncertain
  deriving DecidableEq

/-- Exclusive creation of a reader at genesis. `credential` is the digest
of the token that its requests will carry. -/
def createReader (v : Vault) (key : ReaderKey) (genesis credential : Bytes) : IO Created := do
  if key.root != v.rootId || key.revision != 2 then return .«exists»
  try
    let out ← v.db.transaction do
      let root ← readRoot v.db v.rootId true
      unless ← v.current root do return .abort Created.uncertain
      let made ← v.db.exec ("INSERT INTO cylor.reader (root_id, reader_id, app, revision, " ++
        "archive, credential, version, count, commitment) VALUES (decode($1, 'hex'), " ++
        "$2::cylor.nat, decode($3, 'hex'), 2, $4::boolean, decode($6, 'hex'), 0, 0, " ++
        "decode($5, 'hex')) ON CONFLICT (root_id, reader_id) DO NOTHING RETURNING 1")
        #[hex v.rootId, nat key.reader, hex key.app, flag key.archive, hex genesis,
          hex credential]
      if made.size != 1 then return .abort .«exists»
      v.advance root
      return .commit .created
    if out == .created then v.acknowledged
    return out
  catch e => v.uncertain e .uncertain

inductive Rekeyed where
  | rekeyed | missing | uncertain
  deriving DecidableEq

/-- Replace the token digest of a reader. Its checkpoint stays as it is.
From the commit on, the earlier token opens nothing. -/
def rekeyReader (v : Vault) (key : ReaderKey) (credential : Bytes) : IO Rekeyed := do
  try
    let out ← v.db.transaction do
      let root ← readRoot v.db v.rootId true
      unless ← v.current root do return .abort Rekeyed.uncertain
      let some before ← v.head key true | return .abort .missing
      if before.credential == credential then fail "a reader token came twice"
      v.db.change 1 ("UPDATE cylor.reader SET credential = decode($3, 'hex')" ++ readerWhere ++
        " AND version = $4::cylor.nat RETURNING 1")
        (v.readerScope key ++ #[hex credential, nat before.version])
      let some after ← v.head key true | fail "reader after write"
      unless after.credential == credential && after.version == before.version do
        fail "reader after write"
      v.advance root
      return .commit .rekeyed
    if out == .rekeyed then v.acknowledged
    return out
  catch e => v.uncertain e .uncertain

inductive Saved where
  | saved (checkpoint : Checkpoint)
  | staleVersion
  | refused
  | uncertain

/-- Apply one verified change to the checkpoint `c` that the caller holds
in full, from `loadReader` or from an earlier save. `Backend.update` gives
the next checkpoint.

The transaction never reads or counts the kept rows, so an archive costs
the same at every length. It locks the reader's row and requires the
version and the head of `c`. It writes the difference, moves the row
counts by what it wrote, and requires each written row and the new head to
come back as sent. Rows that an earlier version wrote are read, counted
and compared only by `loadReader`. -/
def saveReader (v : Vault) (key : ReaderKey) (c : Checkpoint) (change : Change) : IO Saved := do
  try
    let out ← v.db.transaction do
      let root ← readRoot v.db v.rootId true
      unless ← v.current root do return .abort Saved.uncertain
      let some before ← v.head key true | return .abort .refused
      let plan := Service.planSave v.profile key.archive before.version c change
      if let .staleVersion := plan then return .abort .staleVersion
      unless before.shows c do fail "checkpoint before write"
      let .write next := plan | return .abort .refused
      let (records, gaps, conflicts) := match change with
        | .accept kind _ _ => (if key.archive then before.records + 1 else 1,
            if kind == .bridged then before.gaps + 1 else before.gaps, before.conflicts)
        | .conflict _ => (before.records, before.gaps, before.conflicts + 1)
      let scope := v.readerScope key
      v.db.change 1 ("UPDATE cylor.reader SET version = $3::cylor.nat, count = $4::cylor.nat, " ++
        "commitment = decode($5, 'hex'), last_ordinal = $6::cylor.nat, adopted = " ++
        "$7::cylor.nat, records = $9::cylor.nat, gaps = $10::cylor.nat, conflicts = " ++
        "$11::cylor.nat" ++ readerWhere ++ " AND version = $8::cylor.nat RETURNING 1")
        (scope ++ #[nat next.version, nat next.count, hex next.commitment,
          next.lastOrdinal.bind nat, next.adopted.bind nat, nat c.version, nat records,
          nat gaps, nat conflicts])
      match change with
      | .accept _ record _ =>
        unless key.archive do
          v.db.change before.records ("DELETE FROM cylor.reader_record" ++ readerWhere ++
            " RETURNING 1") scope
        let back ← v.db.one ("INSERT INTO cylor.reader_record (root_id, reader_id, seq, k, " ++
          "ordinal, commitment, document, package) VALUES (decode($1, 'hex'), $2::cylor.nat, " ++
          "$3::cylor.nat, $4::cylor.nat, $5::cylor.nat, decode($6, 'hex'), decode($7, 'hex'), " ++
          "decode($8, 'hex')) RETURNING " ++ signedColumns "")
          (scope ++ #[nat next.version] ++ signedParams record)
        unless (← signed back 0) == record do fail "record after write"
        if gaps == before.gaps + 1 then
          let some (first, stop) := next.gaps.getLast? | fail "gap"
          let back ← v.db.one ("INSERT INTO cylor.reader_gap (root_id, reader_id, seq, " ++
            "first_index, end_index) VALUES (decode($1, 'hex'), $2::cylor.nat, $3::cylor.nat, " ++
            "$4::cylor.nat, $5::cylor.nat) RETURNING first_index::text, end_index::text")
            (scope ++ #[nat next.version, nat first, nat stop])
          unless (← cellNat back 0, ← cellNat back 1) == (first, stop) do fail "gap after write"
      | .conflict e =>
        let back ← v.db.one ("INSERT INTO cylor.reader_conflict (root_id, reader_id, seq, " ++
          "first_k, first_ordinal, first_commitment, first_document, first_package, second_k, " ++
          "second_ordinal, second_commitment, second_document, second_package, bridge) VALUES " ++
          "(decode($1, 'hex'), $2::cylor.nat, $3::cylor.nat, $4::cylor.nat, $5::cylor.nat, " ++
          "decode($6, 'hex'), decode($7, 'hex'), decode($8, 'hex'), $9::cylor.nat, " ++
          "$10::cylor.nat, decode($11, 'hex'), decode($12, 'hex'), decode($13, 'hex'), " ++
          "decode($14, 'hex')) RETURNING " ++ conflictColumns)
          (scope ++ #[nat next.version] ++ signedParams e.first ++ signedParams e.second ++
            #[e.bridge.map (fun (b : Reader.Payload) => hexPacked b.data)])
        unless (← conflict back) == e do fail "conflict after write"
      let some after ← v.head key true | fail "checkpoint after write"
      unless after.shows next && after.credential == before.credential &&
          after.records == records && after.gaps == gaps && after.conflicts == conflicts do
        fail "checkpoint after write"
      v.advance root
      return .commit (.saved next)
    if out matches .saved _ then v.acknowledged
    return out
  catch e => v.uncertain e .uncertain

end Vault
end Cylor.Postgres
