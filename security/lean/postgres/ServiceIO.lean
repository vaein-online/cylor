/-
The service process: two local sockets, one request line and one reply
line per connection. The loop takes one connection at a time, so a reply
leaves before the next request is read.
-/
import CylorService
import CylorLocal

namespace Cylor.ServiceIO

open Cylor.Crypto Cylor.Wire Cylor.Host Cylor.Service Cylor.HistoryIO
open Cylor.Pg (Db listen accept peer uid line send hangUp)
open Backend (Owner ReaderKey Checkpoint)

def usage := "create DIR RUN CONNINFO PROFILE PRINCIPAL [--parallel] [--archive-bytes N] | " ++
  "serve DIR RUN CONNINFO [--parallel] [--archive-bytes N]"

def help := s!"cylorService {usage}
DIR is the signer's own directory. `create` makes it, with a fresh seed.
RUN is an existing directory for the sockets `clients` and `control`.
CONNINFO is a libpq connection string without a password.
--parallel builds each tree on four cores for this process (default serial).
N limits retained bytes per archive (default {defaultArchiveBytes}).
  clients  PRINCIPAL GENERATION TOKEN then one of
           plain CONTEXT DOC | publish APP K DOC | read APP K
           checkpoint READER READER-TOKEN APP compact|archive
           receive READER READER-TOKEN APP compact|archive DOC PACKAGE BRIDGE FLAGS
  control  status | stop | retire
           reader READER APP compact|archive | reader-token READER APP compact|archive
           recover signer-fenced primary-exclusive identity-matches latest
           handoff PRINCIPAL GENERATION NEW-PRINCIPAL
Lowercase hex (- for empty), decimal numbers. See security/POSTGRES.md."

/-- The longest request line. -/
def lineLimit : UInt32 := 4194304

/-- The longest document, the longest application or context, and the
longest bridge of one `receive`, in bytes. A longer one is refused before
anything is reserved or read. -/
def documentLimit : Nat := 1048576
def contextLimit : Nat := 4096
def bridgeLimit : Nat := 786432

/-- Whatever `publish` accepts, a reader can `receive`: the line with the
longest document, its package, the longest application and bridge, the
two tokens and the other words fits the line limit. Checked for the
profile when the service starts. -/
def fits (p : Profile) : Bool :=
  2 * (documentLimit + (historyPackage p).size + contextLimit + bridgeLimit) + 1024 ≤
    lineLimit.toNat

private def within (what : String) (limit : Nat) (x : Bytes) : IO Bytes :=
  if x.length ≤ limit then pure x
  else throw <| IO.userError s!"{what} longer than {limit} bytes"

private def document (word : String) : IO Bytes := do
  within "document" documentLimit (← bytes word)

/-- `receive` keeps the decoded bytes in the reader's packed representation.
The wire's dash denotes an empty byte string here. -/
private def packedBytes (word : String) : IO ByteArray := do
  if word == "-" then return .empty
  requireSome (Pg.unhexPacked word) "expected hex"

private def packedRecord (doc package : String) : IO Reader.Record := do
  let bytes ← packedBytes doc
  if bytes.size > documentLimit then
    throw <| IO.userError s!"document longer than {documentLimit} bytes"
  return ⟨⟨bytes⟩, ⟨← packedBytes package⟩⟩

/-- The bridge has its own two sentinels for absent and present but empty. -/
private def packedBridge (word : String) : IO (Option ByteArray) := do
  if word == "-" then return none
  if word == "." then return some .empty
  return some (← packedBytes word)

private def context (word : String) : IO Bytes := do
  within "context" contextLimit (← bytes word)

private def denied : Denied → String
  | .retired => "retired"
  | .stopped => "stopped"
  | .refused => "refused"
  | .busy => "busy"

/-- `halted` tells a client that its request failed part way and that the
authority stopped. A position that the request reserved stays spent. -/
private def reply (out : Outcome α) (done : α → String) : String :=
  match out with
  | .denied why => denied why
  | .halted => "halted"
  | .done answer => done answer

private def control : Control → String
  | .owner owner token => s!"owner {owner.principal} {owner.generation} {hex token}"
  | .reader token => s!"reader {hex token}"
  | .stopped => "stopped"
  | .refused => "refused"
  | .busy => "busy"
  | .retired => "retired"

private def retention (word : String) : IO Bool :=
  match word with
  | "compact" => pure false
  | "archive" => pure true
  | _ => throw <| IO.userError "expected compact or archive"

private def readerReply (showValue : α → String) : ReaderAnswer α → String
  | .ok value => showValue value
  | .refused => "refused"
  | .archiveLimit => "archive-limit"

private def checkpointLine (c : Checkpoint) : String :=
  let adopted := (c.adopted.map toString).getD "-"
  let gaps := if c.gaps.isEmpty then "-"
    else ",".intercalate (c.gaps.map fun (a, b) => s!"{a}:{b}")
  s!"checkpoint {c.version} {c.count} {hex c.commitment} " ++
    s!"{(c.lastOrdinal.map (· + 1)).getD 0} {c.verifiedPrefix} {adopted} {gaps} " ++
    s!"{c.retained.length} {c.conflicts.length}"

variable {p : Profile}

/-- One request of a client. The first three words name the owner and
carry the token of its generation. -/
def client (A : Authority p) : List String → IO String
  | principal :: generation :: token :: command => do
    let who : Caller := ⟨⟨← number principal, ← number generation⟩, ← bytes token⟩
    let key (reader app mode : String) : IO ReaderKey := do
      return ⟨← number reader, A.rootId, ← context app, 2, ← retention mode⟩
    match command with
    | ["plain", label, doc] =>
      return reply (← A.plain who (← context label) (← document doc)) signed
    | ["publish", app, k, doc] =>
      return reply (← A.publish who (← context app) (← number k) (← document doc)) published
    | ["read", app, k] =>
      return reply (← A.read who (← context app) (← number k)) fun
        | some (package, skip) => s!"row {hex package} {hex skip}"
        | none => "none"
    | ["checkpoint", reader, pass, app, mode] =>
      return reply (← A.checkpoint who (← key reader app mode) (← bytes pass))
        (readerReply checkpointLine)
    | ["receive", reader, pass, app, mode, doc, package, proof, flags] =>
      unless ["-", "a", "f", "af"].contains flags do throw <| IO.userError "flags"
      let delivery : Reader.Delivery := ⟨← packedBridge proof, flags.contains 'a', flags.contains 'f'⟩
      if (delivery.bridge.map (·.size)).getD 0 > bridgeLimit then
        throw <| IO.userError s!"bridge longer than {bridgeLimit} bytes"
      let record ← packedRecord doc package
      return reply (← A.receive who (← key reader app mode) (← bytes pass) record delivery)
        (readerReply verdict)
    | _ => throw <| IO.userError "unknown request"
  | _ => throw <| IO.userError "unknown request"

/-- `retired` alone says that the database carries the mark too. Otherwise
the reason follows, and `retire` can be sent again. -/
private def retired (A : Authority p) : IO String := do
  let reason ← A.reason.get
  return if reason.isEmpty then "retired" else s!"retired {reason}"

/-- One command of the supervisor. A recovery names each of the four
facts that the supervisor asserts. -/
def supervisor (A : Authority p) : List String → IO String
  | ["status"] => do
    match ← A.mode.get with
    | .retired => retired A
    | .stopped => return s!"stopped {← A.reason.get}"
    | .live l => return s!"live {l.owner.principal} {l.owner.generation}"
  | ["stop"] => control <$> A.stop
  | ["retire"] => do
    match ← A.retire with
    | .retired => retired A
    | other => return control other
  | "recover" :: facts => do
    let known := ["signer-fenced", "primary-exclusive", "identity-matches", "latest"]
    unless facts.all known.contains do throw <| IO.userError "unknown fact"
    let has := facts.contains
    control <$> A.recover ⟨has "signer-fenced", has "primary-exclusive", has "identity-matches",
      has "latest"⟩
  | ["handoff", principal, generation, next] => do
    control <$> A.handoff ⟨← number principal, ← number generation⟩ (← number next)
  | ["reader", reader, app, mode] => do
    control <$> A.createReader ⟨← number reader, A.rootId, ← context app, 2, ← retention mode⟩
  | ["reader-token", reader, app, mode] => do
    control <$> A.rekeyReader ⟨← number reader, A.rootId, ← context app, 2, ← retention mode⟩
  | _ => throw <| IO.userError "unknown command"

def say (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

/-- Serve until the process ends. Clients connect to `RUN/clients`, the
supervisor to `RUN/control`, which only the service's own user or root
may use. `also` adds commands to the control socket of a test build. -/
def serve (A : Authority p) (run : String)
    (also : List String → Option (IO String) := fun _ => none) : IO Unit := do
  unless fits p do throw <| IO.userError "the request limits do not fit this profile"
  let me ← uid
  let clients ← listen (run ++ "/clients") 0o660
  let controls ← listen (run ++ "/control") 0o600
  say "listening"
  repeat
    let (connection, fromSupervisor) ← accept clients controls
    let work : IO String := do
      if fromSupervisor then
        let other ← peer connection
        unless other == me || other == 0 do throw <| IO.userError "not the supervisor"
      let words := (← line connection lineLimit).splitOn " "
      if words.contains "" then throw <| IO.userError "missing field, use - for empty bytes"
      if fromSupervisor then
        match also words with
        | some extra => extra
        | none => supervisor A words
      else client A words
    let answer ← match ← work.toBaseIO with
      | .ok text => pure text
      | .error e => pure s!"error {e}"
    try send connection (answer ++ "\n") catch _ => pure ()
    hangUp connection

/-- Use exactly the function in Local.scheduled_slot. Never send the
stateful hash tracer or any other probe to a worker. -/
private def withParallel (probe : Probe) : Probe :=
  { probe with buildSlot := fun p _ => (Local.scheduled p (Xmss.fourWay (height p.width))).slot }

/-- Check the service callback itself, for the root slot and any child.
The request thread may be using a different provider to trace XMSS. -/
theorem parallel_slot (probe : Probe) {p : Profile} (tasks : Xmss.TaskResults) {hashes : Hashes Id}
    (same : ThrowsOrAnswers (ε := IO.Error) (σ := IO.RealWorld) openSSL hashes)
    (tracer : Hashes IO) (inst : V3.Instance p) (slot : V3.Slot p) :
    (throwing IO.Error IO.RealWorld).rel
      ((withParallel probe).buildSlot p tracer inst slot) (inst.slotKeys hashes slot) :=
  Local.scheduled_slot tasks same inst slot

/-- Parse only the arguments following the fixed operands. Reject duplicate
options before opening the directory or connecting to the database. -/
private def options (probe : Probe) (args : List String) (parallel : Bool)
    (limit : Option Nat := none) : IO (Probe × Nat) := do
  match args with
  | [] => return (if parallel then withParallel probe else probe, limit.getD defaultArchiveBytes)
  | "--parallel" :: rest =>
    if parallel then throw <| IO.userError help
    options probe rest true limit
  | "--archive-bytes" :: n :: rest =>
    if limit.isSome then throw <| IO.userError help
    options probe rest parallel (some (← number n))
  | _ => throw <| IO.userError help

/-- Start from the command line. `probe`, `wrap`, `also` and `hashes` are
for test builds. -/
def main (args : List String) (probe : Probe := {}) (wrap : Db → Db := id)
    (also : List String → Option (IO String) := fun _ => none)
    (hashes : Hashes IO := openSSL) : IO Unit := do
  -- Also accept the leading flag used by checkService and cylorRef.
  let parallel := args.head? == some "--parallel"
  match (if parallel then args.drop 1 else args) with
  | "create" :: dir :: run :: conninfo :: profile :: principal :: rest => do
    let (probe, limit) ← options probe rest parallel
    let code ← number profile
    let p ← if h : code < 256 then pure (Profile.ofByte ⟨code, h⟩)
      else throw <| IO.userError "profile"
    -- The directory is made exclusively later on. This only says it sooner
    -- and in plain words.
    if ← System.FilePath.pathExists dir then
      throw <| IO.userError s!"{dir} exists. create never touches an existing signer directory."
    let (A, first) ← Authority.create hashes (wrap <$> Db.open conninfo) probe dir p
      (← number principal)
    say s!"key {hex A.publicKey}"
    say s!"root {hex A.rootId}"
    say (control first)
    unless first matches .owner _ _ do say s!"reason {← A.reason.get}"
    serve { A with archiveBytes := limit } run also
  | "serve" :: dir :: run :: conninfo :: rest => do
    let (probe, limit) ← options probe rest parallel
    let ⟨_, A⟩ ← Authority.load hashes (wrap <$> Db.open conninfo) probe dir
    say s!"key {hex A.publicKey}"
    say s!"root {hex A.rootId}"
    say (← supervisor A ["status"])
    serve { A with archiveBytes := limit } run also
  | _ => throw <| IO.userError help

end Cylor.ServiceIO
