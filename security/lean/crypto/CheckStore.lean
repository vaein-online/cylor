/- Only the recovery test process can pause at a storage boundary. -/
import StoreIO

open Cylor.StoreIO

private def boundary (armed : IO.Ref String) (event : String) : IO Unit := do
  if (← armed.get) == event then
    answer s!"paused {event}"
    -- The harness keeps stdin open and sends SIGKILL. Never continue the write.
    let _ ← (← IO.getStdin).getLine
    throw <| IO.userError "expected process termination"

def main (args : List String) : IO Unit := do
  IO.eprintln warning
  let armed ← IO.mkRef ""
  run args (boundary armed) fun handle => commands fun
    | ["pause", event] => do
      armed.set event
      return "armed"
    | words => handle words
