/- Simulated test port. No PostgreSQL, real primitive or restore evidence. -/
import BackendTests

open Cylor Cylor.Backend BackendTests

private def fakeHash (input : Bytes) : Signing.Fixed 64 :=
  let n := input.foldl (fun acc b => (acc * 31 + b.val) % 65536) 0
  ⟨be 64 n, be_length ..⟩

private def simulation (profile : Wire.Profile) (archive : Bool) : IO Port := do
  let cfg : Config := ⟨⟨profile, fakeHash [0], fakeHash⟩, 7, app, archive⟩
  let state ← IO.mkRef (initial cfg first.principal)
  let result ← IO.mkRef ([] : Bytes)
  let run := fun e => do
    let (next, out) := step cfg (← state.get) e
    state.set next
    match out with
    | .publisher (.invoked call) =>
      result.set (pathEnc call.address)
      return (out, [call])
    | _ => return (out, [])
  return {
    key := cfg.key
    hash := fun input => pure (fakeHash input).val
    run
    branch := do return (← state.get).publisher.phase.stored
    record := result.get
    close := pure () }

-- Simulate an isolated old worker using its seed after a successful handoff.
-- The authority still refuses the request and no database row changes.
private def staleWorker (profile : Wire.Profile) (archive : Bool) : IO Port := do
  let p ← simulation profile archive
  let transferred ← IO.mkRef false
  let run := fun e => do
    let (out, entries) ← p.run e
    if let .owner _ := out then transferred.set true
    if let .request who .enter := e then
      if who == first && (← transferred.get) then
        return (out, ⟨[1], some ⟨[1], [2]⟩⟩ :: entries)
    return (out, entries)
  return { p with run }

def main : IO Unit := do
  suite simulation
  try
    suite staleWorker
    throw <| IO.userError "missed stale worker"
  catch error =>
    unless (error.toString.splitOn "unexpected XMSS trace").length == 2 do throw error
  IO.println "PASS  backend contract (simulated): 10 scenarios and a rejected stale-worker trace"
