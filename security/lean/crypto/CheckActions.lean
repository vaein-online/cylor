/- Native comparison bench. Start with the chain, application and key.
Each command prints its status and the entire resulting snapshot. Fields
are hex, with "-" for zero bytes. Only public test inputs belong here. -/
import CylorOpenSSL
import Cylor.OrderedActions
import HistoryIO

open Cylor Cylor.Crypto Cylor.Crypto.V3.Actions.Classified
open Cylor.Crypto.V3.Actions (Domain Transaction)
open Cylor.Crypto.V3.Actions.Ordered (consumed classified)
open Cylor.HistoryIO (hex bytes digits number)

private def field (b : Bytes) : String :=
  if b.isEmpty then "-" else hex b

private def header (d : Domain) (root : V3.Compact.State) : IO Unit := do
  IO.println s!"domain {field d.chain} {field d.application}"
  IO.println ("root " ++ " ".intercalate ((root.key :: root.held).map field))

private def receipt (kind : String) (r : V3.Actions.Receipt) : IO Unit := do
  let effect := match r.effect with
    | none => ""
    | some a => s!" {field a.identifier} {field a.body}"
  IO.println s!"{kind} {digits r.verdict.address} {field r.verdict.signature}{effect}"

private def dumpSet (keys : List Bytes) (receipts : List V3.Actions.Receipt) : IO Unit := do
  for key in keys do IO.println s!"consumed {field key}"
  for r in receipts do receipt "valid" r

private def dump (bindings : List (Bytes × Bytes)) (receipts : List Receipt) : IO Unit := do
  for (key, body) in bindings do IO.println s!"binding {field key} {field body}"
  for r in receipts do
    let kind := match r.classification with
      | .first => "first"
      | .retry => "retry"
      | .conflict => "conflict"
    receipt kind r.toReceipt

private def transaction (line : String) : IO Transaction := do
  let [identifier, body, payload] := line.trim.splitOn " "
    | throw <| IO.userError "expected identifier, body and payload"
  return ⟨⟨← bytes identifier, ← bytes body⟩, ← bytes payload⟩

/-- Fail inside verification, after the root identifier has been computed. -/
private def failing : Hashes IO :=
  { openSSL with sha512 := fun _ => throw (IO.userError "injected SHA-512 failure") }

/-- Let the first transaction finish. Fail when verification asks for
the root identifier again so the replay must discard its first update. -/
private def failSecond (key : Bytes) : IO (Hashes IO) := do
  let root := Wire.toArray (F Signing.rootLabel [key])
  let seen ← IO.mkRef false
  return { openSSL with sha3_512 := fun input => do
    if input.data == root.data then
      if ← seen.get then throw (IO.userError "injected root failure")
      seen.set true
    openSSL.sha3_512 input }

private def run {σ : Type} (init : Domain → Bytes → σ) (dumpState : σ → IO Unit)
    (one : Hashes IO → σ → Transaction → IO (Bool × σ))
    (many : Hashes IO → σ → List Transaction → IO σ) : IO Unit := do
  let input ← IO.getStdin
  let [chain, app, key] := (← input.getLine).trim.splitOn " "
    | throw <| IO.userError "expected chain, application and key"
  let root ← bytes key
  let mut current := init ⟨← bytes chain, ← bytes app⟩ root
  let mut saved := current
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trim.splitOn " " with
    | ["save"] =>
      saved := current
      IO.println "saved"
    | ["restore"] =>
      current := saved
      IO.println "restored"
    | ["fail-replay"] =>
      let first ← transaction (← input.getLine)
      let second ← transaction (← input.getLine)
      let hashes ← failSecond root
      try
        current ← many hashes current [first, second]
        throw (IO.userError "replay skipped the failure")
      catch e =>
        if e.toString != "injected root failure" then throw e
        IO.println "failed"
    | ["replay", count] =>
      let mut ts := #[]
      for _ in [:(← number count)] do
        ts := ts.push (← transaction (← input.getLine))
      current ← many openSSL current ts.toList
      IO.println "replayed"
    | [op] =>
      unless op == "step" || op == "fail" do throw <| IO.userError "unknown command"
      let tx ← transaction (← input.getLine)
      try
        let (accepted, next) ← one (if op == "fail" then failing else openSSL) current tx
        current := next
        IO.println (if accepted then "accepted" else "refused")
      catch e =>
        if op != "fail" || e.toString != "injected SHA-512 failure" then throw e
        IO.println "failed"
    | _ => throw <| IO.userError "unknown command"
    dumpState current
    IO.println "end"

-- Only the hash indexes need sorting for the Python comparison. Inspect
-- the ordered roots directly so a misplaced key is visible in the dump.
private def ordered {β ρ : Type} (rule : V3.Actions.Ordered.Rule β ρ)
    (showEntries : List (Bytes × β) → List ρ → IO Unit) : IO Unit :=
  run V3.Actions.Ordered.Snapshot.init (fun s => do
      header s.domain s.transport
      showEntries (s.index.root.entries []) s.receipts)
    (fun h s t => do
      let next ← V3.Actions.Ordered.step rule h s t
      return (next.isSome, next.getD s)) (V3.Actions.Ordered.replay rule)

def main (args : List String) : IO Unit := do
  match args with
  | ["--ordered"] => ordered classified dump
  | ["--ordered", "--set"] => ordered consumed fun entries => dumpSet (entries.map Prod.fst)
  | [] =>
    run Snapshot.init (fun s => do
      header s.state.domain s.state.transport
      dump (s.state.bindings.toList.mergeSort (fun a b => decide (a.1 ≤ b.1))) s.receipts)
      (fun h s t => do
        let c ← step h s.state t
        return (c.isSome, s.record c)) replay
  | ["--set"] =>
    run V3.Actions.Snapshot.init (fun s => do
      header s.state.domain s.state.transport
      dumpSet s.state.consumed.toList.mergeSort s.receipts)
      (fun h s t => do
        let c ← V3.Actions.step h s.state t
        return (c.isSome, s.record c)) V3.Actions.replay
  | _ => throw (IO.userError "expected [--ordered] [--set]")
