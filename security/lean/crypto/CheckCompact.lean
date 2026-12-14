/-
Native driver for the chain transport. It keeps named states in memory and
runs one command per line. Every input here is public.

    root NAME            + key                     a root with no certificate
    load NAME COUNT      + key, COUNT certificates  any state, also a damaged one
    copy FROM TO                                    a snapshot, or its restoration
    step NAME [N]        + context, message, payload
    replay NAME COUNT [N] + COUNT times context, message, payload
    time NAME ROUNDS     + context, message, payload
    dump NAME
    quit

With `N`, digest call number `N` of the command fails, counted from 0 over
both digest functions. The answer is then `error`, and the named state is
the one before the command.

A field is a decimal byte count on a line, then that many raw bytes. Raw
bytes in an answer follow its line, with their lengths on the line. The
driver ends at `quit` or at the end of its input.
-/
import CylorOpenSSL
import Cylor.Compact
import TestHashes

open Cylor Cylor.Crypto Cylor.Wire
open Cylor.Crypto.V3 (Compact.State Compact.Transaction Compact.step Compact.replay)

private def number (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw <| IO.userError "expected a number"

private def field : IO Bytes := do
  let input ← IO.getStdin
  let n ← number (← input.getLine).trim
  let mut bytes := ByteArray.empty
  while bytes.size < n do
    let chunk ← input.read (n - bytes.size).toUSize
    if chunk.isEmpty then throw <| IO.userError "short test input"
    bytes := bytes ++ chunk
  return ofArray bytes

/-- The OpenSSL provider, counting each digest call. -/
private def counting (sha512 sha3 : IO.Ref Nat) : Hashes IO where
  sha512 input := do
    sha512.modify (· + 1)
    openSSL.sha512 input
  sha3_512 input := do
    sha3.modify (· + 1)
    openSSL.sha3_512 input

private def provider (fail : Option Nat) (inner : Hashes IO) : IO (Hashes IO) := do
  match fail with
  | some n => Test.failOnce n inner
  | none => return inner

abbrev States := IO.Ref (List (String × Compact.State))

private def get (states : States) (name : String) : IO Compact.State := do
  match (← states.get).lookup name with
  | some st => pure st
  | none => throw <| IO.userError s!"no state {name}"

private def set (states : States) (name : String) (st : Compact.State) : IO Unit :=
  states.modify fun all => (name, st) :: all.filter (·.1 != name)

/-- One transaction. The state changes only through what `step` returns.
The answer is the verdict, the SHA-512 and SHA3-512 call counts and, when
valid, the rebuilt detached signature. A step whose provider fails returns
nothing: without `fail` the driver ends there, with `fail` it answers
`error` and the calls answered before, and stores nothing. -/
private def step (states : States) (name : String) (fail : Option Nat) : IO Unit := do
  let st ← get states name
  let context ← field
  let message ← field
  let payload ← field
  let sha512 ← IO.mkRef 0
  let sha3 ← IO.mkRef 0
  let hashes ← provider fail (counting sha512 sha3)
  let out ← IO.getStdout
  let run := Compact.step hashes st context message payload
  let (verdict, next) ← match fail, ← run.toBaseIO with
    | _, .ok result => pure result
    | none, .error e => throw e
    | some _, .error e =>
      out.putStrLn s!"error;{← sha512.get};{← sha3.get};{e}"
      return
  set states name next
  match verdict with
  | some accepted =>
    let digits := " ".intercalate ("valid" :: accepted.address.map toString)
    out.putStrLn s!"{digits};{← sha512.get};{← sha3.get};{accepted.signature.length}"
    out.write (toArray accepted.signature)
  | none => out.putStrLn s!"invalid;{← sha512.get};{← sha3.get}"

/-- A whole history through `Compact.replay`. One answer line per
transaction, then the state is the one the replay returned. A replay whose
provider fails returns nothing, for no transaction: with `fail` the answer
is the single line `error`, and nothing is stored. -/
private def replay (states : States) (name : String) (count : Nat) (fail : Option Nat) :
    IO Unit := do
  let st ← get states name
  let mut history : Array Compact.Transaction := #[]
  for _ in [:count] do
    let context ← field
    let message ← field
    history := history.push ⟨context, message, ← field⟩
  let out ← IO.getStdout
  let run := Compact.replay (← provider fail openSSL) st history.toList
  let (verdicts, last) ← match fail, ← run.toBaseIO with
    | _, .ok result => pure result
    | none, .error e => throw e
    | some _, .error e =>
      out.putStrLn s!"error;{e}"
      return
  set states name last
  for verdict in verdicts do
    match verdict with
    | some accepted =>
      let digits := " ".intercalate ("valid" :: accepted.address.map toString)
      out.putStrLn s!"{digits};{accepted.signature.length}"
      out.write (toArray accepted.signature)
    | none => out.putStrLn "invalid"

/-- The same transaction `rounds` times against the same state, timed.
Nothing is stored. -/
private def time (states : States) (name : String) (rounds : Nat) : IO Unit := do
  let st ← get states name
  let context ← field
  let message ← field
  let payload ← field
  let start ← IO.monoNanosNow
  let mut valid := 0
  for _ in [:rounds] do
    if ((← Compact.step openSSL st context message payload).1).isSome then valid := valid + 1
  IO.println s!"{valid};{(← IO.monoNanosNow) - start}"

private def dump (states : States) (name : String) : IO Unit := do
  let st ← get states name
  let out ← IO.getStdout
  let lengths := " ".intercalate ((st.key :: st.held).map (toString ·.length))
  let path := " ".intercalate (st.path.map toString)
  out.putStrLn s!"{lengths};{path}"
  for part in st.key :: st.held do out.write (toArray part)

def main : IO Unit := do
  let states : States ← IO.mkRef []
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trim.splitOn " " with
    | ["root", name] =>
      set states name (Compact.State.init (← field))
      IO.println "ok"
    | ["load", name, count] =>
      let key ← field
      let mut held := #[]
      for _ in [:(← number count)] do held := held.push (← field)
      set states name ⟨key, held.toList⟩
      IO.println "ok"
    | ["copy", source, target] =>
      set states target (← get states source)
      IO.println "ok"
    | ["step", name] => step states name none
    | ["step", name, n] => step states name (some (← number n))
    | ["replay", name, count] => replay states name (← number count) none
    | ["replay", name, count, n] => replay states name (← number count) (some (← number n))
    | ["time", name, rounds] => time states name (← number rounds)
    | ["dump", name] => dump states name
    | ["quit"] => break
    | _ => throw <| IO.userError s!"unknown command {line.trim}"
    (← IO.getStdout).flush
