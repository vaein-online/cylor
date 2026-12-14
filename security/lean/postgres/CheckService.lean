/-
The service with pause points and failures, for process tests only. `pause EVENT`
on the control socket arms one event. When the service reaches it, it
prints `paused EVENT` and waits to be killed. `hold EVENT N` waits on the
Nth occurrence instead, until killed or given a line on stdin. Only
`go` continues. Any other line throws at the boundary, e.g. to withhold
a COMMIT answer from the service.

  reserved       the burn is acknowledged, before checking ownership
  activated      the certificate is installed, before the next burn
  enter          a reservation is committed, XMSS has not started
  returned       XMSS returned, nothing is written or released yet
  before-commit  a transaction is complete and COMMIT is not sent
  after-commit   COMMIT was answered and the service has not acted on it
  deliver        a record is committed and its package is not released
  archive-batch  a nonempty cursor fetch returned, before decoding it
                 (traced only while armed)

`trace` prints a delimiter and enables a flushed line per boundary,
including the physical XMSS tree and leaf at the hash provider.

`fail EVENT` arms one failure instead. For the files in the signer
directory the write fails before anything reaches the disk.

  mark           the record of the last acknowledged state version
  identity       the image with the seed, which retirement rewrites
  write          disconnect just before COMMIT
  answer         disconnect just after COMMIT and discard its answer
  evidence HEX   fail SHA3-512 the second time it sees this exact frame
-/
import ServiceIO

open Cylor Cylor.ServiceIO Cylor.Service Cylor.Crypto

/-- An image of the signer directory starts with an eight-byte length and
then its label. Its checksum is the only SHA3-512 call on such bytes. -/
private def carries (input : ByteArray) (label : String) : Bool :=
  let bytes := label.toUTF8
  input.size ≥ 8 + bytes.size && (input.extract 8 (8 + bytes.size)).data == bytes.data

/-- Sleep until the harness sends SIGKILL. A named loop: Lean 4.15 compiles
`repeat IO.sleep 1000` to a panic, because that loop has no way out. -/
private partial def forever : IO Unit := do
  IO.sleep 1000
  forever

def main (args : List String) : IO Unit := do
  IO.eprintln "Test build with pause points. Disposable roots only."
  -- Matched signing runs use ordinary OpenSSL without trace overhead.
  -- Only the test executable accepts a disposable seed line at create.
  if let "--bench" :: mode :: rest := args then
    if rest.contains "--parallel" then throw <| IO.userError "the benchmark mode selects the builder"
    let args ← match mode with
      | "serial" => pure rest
      | "parallel" => pure ("--parallel" :: rest)
      | _ => throw <| IO.userError "expected serial or parallel"
    return ← ServiceIO.main args {
      freshSeed := do HistoryIO.bytes (← (← IO.getStdin).getLine).trim }
  let tracing ← IO.mkRef false
  -- The harness can enable tracing only after the sockets open. Keep
  -- any unexpected signing entries during creation or load as well.
  let early ← IO.mkRef (#[] : Array String)
  let armed ← IO.mkRef ("", 0)
  let boundary (event : String) : IO Unit := do
    if ← tracing.get then say event
    let (name, remaining) ← armed.get
    unless name == event do return
    if remaining > 1 then
      armed.set (name, remaining - 1)
      return
    armed.set ("", 0)
    say s!"paused {event}"
    if remaining == 0 then forever
    else
      unless (← (← IO.getStdin).getLine) == "go\n" do
        throw <| IO.userError s!"injected failure at {event}"
  -- A branch write after a returned parent installs its certificate.
  -- The other branch writes reserve a position.
  let installing ← IO.mkRef false
  let probe : Probe := {
    tap := fun x => do
      match x with
      | .sign _ => installing.set false
      | .wrote .acknowledged =>
        boundary (if ← installing.swap false then "activated" else "reserved")
      | .enter => boundary "enter"
      | .returned _ =>
        installing.set true
        boundary "returned"
      | _ => pure ()
    deliver := boundary "deliver" }
  let failing ← IO.mkRef ""
  let disconnect (db : Pg.Db) (event : String) : IO Unit := do
    if (← failing.get) == event then
      failing.set ""
      db.close
      throw <| IO.userError s!"injected: lost {event}"
  let wrap (db : Pg.Db) : Pg.Db := { db with
    exec := fun sql params => do
      let rows ← db.exec sql params
      if sql.startsWith "FETCH FORWARD" && !rows.isEmpty &&
          (← armed.get).1 == "archive-batch" then boundary "archive-batch"
      return rows
    commit := do
      boundary "before-commit"
      disconnect db "write"
      db.commit
      boundary "after-commit"
      disconnect db "answer" }
  -- The incoming document is hashed once for the verdict, then again
  -- when the reader's keep step checks the second endpoint for storage.
  let evidence ← IO.mkRef (none : Option (ByteArray × Bool))
  let last ← IO.mkRef ByteArray.empty
  let hashes : Hashes IO := { openSSL with
    -- As in CheckPostgres, a signing H_msg immediately follows the
    -- computation of its randomizer. Verification supplies r instead.
    sha512 := fun input => do
      if input.size ≥ 256 && input[63]! == 2 && (input.extract 0 63).data.all (· == 0) &&
          (input.extract 64 128).data == (← last.get).data then
        let tree := HistoryIO.hex (Wire.ofArray (input.extract 128 192))
        let leaf := Wire.value (Wire.ofArray (input.extract 192 256))
        let entry := s!"xmss {tree} {leaf}"
        if ← tracing.get then say entry else early.modify (·.push entry)
      let out ← openSSL.sha512 input
      last.set out.val
      return out
    sha3_512 := fun input => do
      if let some (frame, seen) ← evidence.get then
        if input.data == frame.data then
          if seen then
            evidence.set none
            throw <| IO.userError "injected: evidence hash failed"
          evidence.set (some (frame, true))
      let file ← failing.get
      if (file == "mark" && carries input "cylor-mark-v1") ||
          (file == "identity" && carries input "cylor-signer-v1") then
        failing.set ""
        throw <| IO.userError s!"injected: the write of {file} failed"
      openSSL.sha3_512 input }
  let also : List String → Option (IO String)
    | ["trace"] => some do
      tracing.set true
      for entry in ← early.swap #[] do say entry
      say "trace"
      return "tracing"
    | ["hold", event, n] => some do
      let count ← HistoryIO.number n
      if count == 0 then return "refused"
      armed.set (event, count)
      return "armed"
    | ["pause", event] => some do
      armed.set (event, 0)
      return "armed"
    | ["fail", "evidence", frame] => some do
      evidence.set (some (Wire.toArray (← HistoryIO.bytes frame), false))
      return "armed"
    | ["fail", file] => some do
      failing.set file
      return "armed"
    | _ => none
  ServiceIO.main args probe wrap also hashes
