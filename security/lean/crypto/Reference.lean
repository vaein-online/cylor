/- Executable reference for disposable test material. Only the publisher
holds a seed. Offline queries never open a store or infer audit coverage. -/
import StoreIO

open Cylor Cylor.Crypto Cylor.HistoryIO

private def offline (key : Bytes) : StoreIO.Handler
  | ["verify", context, doc, sig] => do
    match ← V3.verify openSSL key (← bytes context) (← bytes doc) (← bytes sig) with
    | some address => return s!"valid {digits address}"
    | none => return "invalid"
  | ["inspect", app, doc, package] => do
    let record : Reader.Record := .ofBytes (← bytes doc) (← bytes package)
    let some pin ← History.pin openSSL key (← bytes app) | return "invalid"
    match ← History.inspect (Host.verifier openSSL pin) record with
    | .invalid => return "invalid"
    | .impossible => return "impossible"
    | .verified e => return s!"verified {e.k} {hex e.before} {hex e.commitment} {e.ordinal}"
  | ["compare", app, doc, package, otherDoc, otherPackage, proof] => do
    let left : Reader.Record := .ofBytes (← bytes doc) (← bytes package)
    let right : Reader.Record := .ofBytes (← bytes otherDoc) (← bytes otherPackage)
    let skipped ← bridge proof
    let some pin ← History.pin openSSL key (← bytes app) | return "inconclusive"
    let (result, _) ← Host.compare openSSL pin left right skipped
    match result with
    | .agree => return "agree"
    | .conflict _ => return "conflict"
    | .inconclusive => return "inconclusive"
  | _ => throw <| IO.userError "unknown offline command"

private def help := s!"cylorRef offline KEY | {StoreIO.usage}
Prefix a publisher command with --parallel to build each tree on four cores.
Use disposable seeds only. Publisher stdin starts with a 64-byte hex seed.
Reader APP may be @stdin to read it from the first line.
End every line with a newline. Lowercase hex (- for empty), decimal profile and index.
  publisher  plain CONTEXT DOC | publish APP K DOC | recover APP K | head APP | state
  offline    verify CONTEXT DOC SIG | inspect APP DOC PACKAGE
             compare APP DOC PACKAGE DOC PACKAGE BRIDGE
  reader     receive DOC PACKAGE BRIDGE FLAGS | state | retained | evidence
BRIDGE is - for absent, . for empty, or hex. FLAGS are -, f (full), a (adopt), af.
See security/REFERENCE.md for replies and the local store assumptions."

def main (args : List String) : IO Unit := do
  IO.eprintln StoreIO.warning
  let parallel := args.head? == some "--parallel"
  if parallel && args[2]? != some "publisher" then throw <| IO.userError help
  let args := if parallel then args.drop 1 else args
  match args with
  | ["--help"] => IO.println help
  | ["offline", pk] => do StoreIO.commands (offline (← bytes pk))
  | mode :: _ => do
    unless mode == "create" || mode == "open" do throw <| IO.userError help
    StoreIO.run args (fun _ => pure ()) StoreIO.commands parallel
  | [] => throw <| IO.userError help
