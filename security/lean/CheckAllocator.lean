/-
Test-only driver. Emit one line per prefix of the toy decision tree for
test_allocator.py. Certificates here contain the toy address itself.
-/
import Cylor.Traces

open Cylor Cylor.Allocator

private def toyShape := [2, 2, 3]
private def plain : Request := ⟨[], [7]⟩

private def check (label : String) (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"trace {label}: {reason}"

private def send (label : String) (ds : List Nat) (s : State)
    (cmd : Command) (expected : Report) (epoch := s.epoch) : IO State := do
  let (t, report) := step ds s ⟨epoch, cmd⟩
  check label (report == expected)
    s!"{repr cmd} at epoch {epoch} expected {repr expected}, got {repr report}"
  return t

private def restart (label : String) (ds : List Nat) (s : State) : IO State := do
  let stopped ← send label ds s .interrupt .stopped
  check label (stopped.epoch == s.epoch + 1) "missing fence"
  let _ ← send label ds stopped (.reserve plain) .refused
  let _ ← send label ds stopped .recover .refused s.epoch
  let t ← send label ds stopped .recover .recovered
  check label (t.phase.stored == s.phase.stored) "wrong durable branch after recovery"
  return t

private def stamp (a : List Nat) : Bytes :=
  a.map fun i => ⟨i % 256, Nat.mod_lt _ (by decide)⟩

/-- S commits the record. X loses it. Check that interruptions on both
sides of the call have the same continuation before exploring it once. -/
private def walk : Nat → State → String → IO Unit
  | 0, _, path => throw <| IO.userError s!"trace {path}: exceeded the toy tree"
  | fuel+1, s, path => do
    let (held, .reserved a) := step toyShape s ⟨s.epoch, .reserve plain⟩
      | do
        let t ← send path toyShape s (.reserve plain) .exhausted
        let u ← restart path toyShape t
        let _ ← send path toyShape u (.reserve plain) .exhausted
        IO.println s!"{path} -"
        return
    IO.println s!"{path} {String.intercalate "." (a.map toString)}"
    let bytes := stamp a
    let bottom := a.length == toyShape.length
    let job := Call.mk a (if bottom then some plain else none)
    let _ ← send path toyShape held (.reserve plain) .refused
    let _ ← send path toyShape held .finish .refused
    let signed ← send path toyShape held (.invoke bytes) (.invoked job)
    let _ ← send path toyShape signed (.invoke bytes) .refused

    let lost := path ++ "X"
    let before ← restart lost toyShape held
    let after ← restart lost toyShape signed
    check lost (before.phase.stored == after.phase.stored) "crash outcomes differ"
    let _ ← send lost toyShape before (.invoke bytes) .refused
    let _ ← send lost toyShape after .finish .refused
    walk fuel after lost

    let success := path ++ "S"
    let parents := (List.range (a.length - 1)).map fun k => stamp (a.take (k+1))
    let completed ← send success toyShape signed .finish
      (if bottom then .delivered parents bytes else .activated)
    let cached := if bottom then parents else parents ++ [bytes]
    let resumed ← restart success toyShape completed
    let replay ← send success toyShape resumed .resend (.cached cached)
    check success (replay.phase.stored == completed.phase.stored) "resend mutated the branch"
    walk fuel replay success

private def boundaryChecks : IO Unit := do
  -- A suspended worker returns while the new owner has a live reservation.
  let ds := profile 2 2
  let label := "0x22/1023"
  let s : State := ⟨0, .idle (.active 0 [8] (.active 0 [9] (.next 1023)))⟩
  let r ← send label ds s (.reserve plain) (.reserved [0,0,1023])
  let t ← restart label ds r
  let app : Request := ⟨[1], [7]⟩
  let u ← send label ds t (.reserve app) (.reserved [0,0,1024])
  let v ← send label ds u (.invoke [3]) .refused s.epoch
  let w ← send label ds v (.invoke [4]) (.invoked ⟨[0,0,1024], some app⟩)
  let x ← send label ds w .finish .refused s.epoch
  let y ← send label ds x .finish (.delivered [[8],[9]] [4])
  let _ ← send label ds y (.reserve plain) (.reserved [0,0,1025])

  -- Only the outer certificate survives. Abandon the entire bottom slot.
  let stopped ← send label ds y .interrupt .stopped
  let trimmed ← send label ds stopped (.abandon 1) .stopped
  let current ← send label ds trimmed .recover .recovered
  let _ ← send label ds current .resend (.cached [[8]])
  let _ ← send label ds current (.reserve plain) (.reserved [0,1])

  -- Synthetic final active branch. No earlier position needs to be enumerated.
  let ds := profile 15 15
  let label := "0xFF/last"
  let i := 2^24 - 1
  let a := List.replicate 16 i
  let branch := (List.range 15).foldl (fun c _ => Branch.active i [5] c) (.next i)
  let s : State := ⟨0, .idle branch⟩
  let terminal := 2 ^ (24 * ds.length)
  check label (cut 0 ds branch == terminal - 1) "last ordinal"
  let r ← send label ds s (.reserve plain) (.reserved a)
  let t ← send label ds r (.invoke [6]) (.invoked ⟨a, some plain⟩)
  let u ← send label ds t .finish (.delivered (List.replicate 15 [5]) [6])
  check label (cut 0 ds u.phase.stored == terminal) "terminal wrapped"
  let v ← restart label ds u
  let _ ← send label ds v (.reserve plain) .exhausted

def main : IO Unit := do
  boundaryChecks
  walk 19 initial "R"
