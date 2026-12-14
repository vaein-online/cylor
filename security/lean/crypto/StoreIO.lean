/- Synchronous sessions shared by the reference and the process-kill tests. -/
import CylorLocal
import HistoryIO

namespace Cylor.StoreIO

open Crypto Wire Host HistoryIO

def warning := "Research only. Restoring a snapshot can reuse signing positions or roll back reader checkpoints."

def usage := "create publisher DIR PROFILE | open publisher DIR KEY | create|open reader DIR KEY APP compact|archive"

def answer (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

abbrev Handler := List String → IO String

/-- EOF between requests is clean. An interrupted line can end in
perfectly valid hex, so never dispatch it as a shorter document. -/
private def nextLine : IO (Option String) := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return none
  unless line.endsWith "\n" do throw <| IO.userError "unterminated line"
  return some line.trim

def inputBytes : IO Bytes := do
  let some field ← nextLine | throw <| IO.userError "missing input"
  if field.isEmpty then throw <| IO.userError "use - for empty bytes"
  bytes field

def commands (handle : Handler) : IO Unit := do
  repeat
    let some line ← nextLine | break
    let words := line.splitOn " "
    if words.contains "" then throw <| IO.userError "missing field, use - for empty bytes"
    answer (← handle words)

def publisher {p : Profile} (P : HistoryPublisher p) (calls : IO.Ref Nat) :
    List String → IO String
  | ["publish", app, k, doc] => do
    return published (← P.publish (← bytes app) (← number k) (← bytes doc))
  | ["plain", context, doc] => do
    return signed (← P.plain (← bytes context) (← bytes doc))
  | ["recover", app, k] => do
    match ← P.recover (← bytes app) (← number k) with
    | .row package skip => return s!"row {hex package} {hex skip}"
    | .missing => return "none"
    | .closed => return "closed"
  | ["head", app] => do
    let view ← P.ledger.view (← bytes app) 0
    let commitment := (view.last.map (hex ·.commitment)).getD "-"
    return s!"head {view.count} {commitment}"
  | ["state"] => do
    let branch := (← P.shadow.get).state.phase.stored
    let plan := Allocator.plan (Signer.shape p) branch
    let next := (plan.map (digits ·.address)).getD "exhausted"
    let certs := (Allocator.certificates branch).map hex
    return " ".intercalate (["state", next, toString (← calls.get)] ++ certs)
  | _ => throw <| IO.userError "unknown publisher command"

private def showRecord (r : Reader.Record) : String :=
  s!"{if r.document.isEmpty then "-" else hex r.document} {hex r.package}"

private def reader (R : HistoryReader) (evidence : IO (List Reader.Evidence)) :
    List String → IO String
  | ["receive", doc, package, proof, flags] => do
    unless ["-", "a", "f", "af"].contains flags do throw <| IO.userError "flags"
    let delivery : Reader.Delivery := ⟨← bridge proof, flags.contains 'a', flags.contains 'f'⟩
    match ← R.receive (.ofBytes (← bytes doc) (← bytes package)) delivery with
    | .decision d => return verdict d
    | .storageError => return "storage-error"
    | .closed => return "closed"
  | ["state"] => do
    let c ← requireSome (← R.current) "closed reader"
    return stateLine R c c.kept.length
  | ["retained"] => do
    let c ← requireSome (← R.current) "closed reader"
    return " ".intercalate ("retained" :: c.kept.map (showRecord ·.record))
  | ["evidence"] => do
    let tuples ← (← evidence).mapM fun e => do
      let (.conflict _, _) ← Host.compare openSSL R.pin e.first e.second (e.bridge.map toArray)
        | throw <| IO.userError "stored conflict did not replay"
      let proof := match e.bridge with
        | none => "-"
        | some [] => "."
        | some bs => hex bs
      return s!"{showRecord e.first} {showRecord e.second} {proof}"
    return " ".intercalate ("evidence" :: tuples)
  | _ => throw <| IO.userError "unknown reader command"

def run (args : List String) (boundary : Local.Boundary) (serve : Handler → IO Unit)
    (parallel : Bool := false) : IO Unit := do
  match args with
  | [mode, "publisher", path, config] =>
    let (action, p) ← match mode with
      | "create" => do
        let code ← number config
        if h : code < 256 then pure (Local.PublisherMode.create, Profile.ofByte ⟨code, h⟩)
        else throw <| IO.userError "profile"
      | "open" => do
        let key ← bytes config
        let parsed ← requireSome (TrustedKey.decode key) "public key"
        pure (Local.PublisherMode.reopen key, parsed.profile)
      | _ => throw <| IO.userError "expected create or open"
    let seed ← requireSome (digest? (toArray (← inputBytes))) "expected 64-byte test seed"
    let calls ← IO.mkRef 0
    let tap : Signer.Input → IO Unit := fun x => do
      if x matches .enter then calls.modify (· + 1)
    Local.withPublisher path action p seed boundary (fun P => do
      answer s!"key {hex P.publicKey}"
      serve (publisher P calls)) tap
      (Local.scheduled p (if parallel then Xmss.fourWay (height p.width) else Xmss.serial))
  | [mode, "reader", path, pk, app, retention] =>
    let action ← match mode with
      | "create" => pure Local.ReaderMode.create
      | "open" => pure Local.ReaderMode.reopen
      | _ => throw <| IO.userError "expected create or open"
    unless ["compact", "archive"].contains retention do throw <| IO.userError "retention"
    let application ← if app == "@stdin" then inputBytes else bytes app
    let scope : Reader.Scope := ⟨← bytes pk, application, retention == "archive"⟩
    Local.withReader path action scope boundary fun R evidence => do
      answer "reader"
      serve (reader R evidence)
  | _ => throw <| IO.userError usage

end Cylor.StoreIO
