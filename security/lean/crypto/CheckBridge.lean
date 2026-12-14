/-
Public fixtures only. Python supplies the exact v3 verification queries
that succeeded under the pinned key. Lean reconstructs the queries,
computes the history hashes and selects the evidence.
-/
import CylorOpenSSL
import Cylor.Seeds
import Cylor.Comparison

open Cylor Cylor.Crypto Cylor.History Cylor.Wire System
open Cylor.Reader (Record Evidence)

private structure Sample where
  record : Record
  accepted : Option Bytes

private def readOptional (path : FilePath) : IO (Option ByteArray) := do
  if ← path.pathExists then return some (← IO.FS.readBinFile path)
  return none

private def load (dir : FilePath) (name : String) : IO Sample := do
  let document := ofArray (← IO.FS.readBinFile (dir / s!"{name}.doc"))
  let pkg := ofArray (← IO.FS.readBinFile (dir / s!"{name}.pkg"))
  let accepted := (← readOptional (dir / s!"{name}.ctx")).map ofArray
  return ⟨.ofBytes document pkg, accepted⟩

private def verify (p : Profile) (samples : List Sample) (x m : Bytes) (sig : Signature) :
    IO Bool := do
  let bytes := (signature p).put sig
  return samples.any fun s => s.accepted == some x && s.record.document == m &&
    s.record.package.drop (48 + 64) == bytes

private def verdict : Comparison → String
  | .agree => "agree"
  | .conflict _ => "conflict"
  | .inconclusive => "inconclusive"

/-- Adapt the link result to Reader.receive for one fresh or retained
checkpoint. No adoption, coverage or persistence is simulated here. -/
private def receive (v : Verifier IO) (prior : Option Record) (right : Record)
    (bridge : Option ByteArray) (path : FilePath) : IO String := do
  let h ← match prior with
    | none => initialHead v.domain
    | some left => do
      let .verified a ← inspect v left | throw <| IO.userError "invalid checkpoint"
      pure a.after
  match ← inspect v right with
  | .invalid => return "invalid"
  | .impossible => return "impossible"
  | .verified b =>
    IO.FS.writeBinFile path (toArray (be 48 b.k ++ b.before ++ b.commitment ++ be 48 b.ordinal))
    if b.after.count = h.count then return if b.after = h then "stale" else "conflict"
    if h.count == 0 && b.k > 0 && bridge.isNone then return "authentic"
    if forward : h.count ≤ b.k then
      match ← History.link v.profile v.domain h b forward bridge with
      | .linked => return "linked"
      | .bridged => return "bridged"
      | .bad_bridge => return "bad_bridge"
      | .gap => return "gap"
      | .conflict _ => return if prior.isSome then "conflict" else "impossible"
    throw <| IO.userError "expected forward or same-index case"

private def output (path : FilePath) (ev : Evidence) : IO Unit := do
  let record := fun (r : Record) => B r.document ++ B r.package
  let proof := match ev.bridge with
    | none => [0]
    | some b => 1 :: B b
  IO.FS.writeBinFile path (toArray (record ev.first ++ record ev.second ++ proof))

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected fixture directory"
  let dir := FilePath.mk path
  let pk := ofArray (← IO.FS.readBinFile (dir / "key"))
  let some key := TrustedKey.decode pk | throw <| IO.userError "invalid pinned key"
  let app := ofArray (← IO.FS.readBinFile (dir / "app"))
  let root := ofArray (← V3.rootId openSSL pk).val
  let d : DomainM IO := ⟨root, app, fun x => do return ofArray (← openSSL.sha3_512 (toArray x)).val⟩
  IO.FS.writeBinFile (dir / "genesis") (toArray (← initialHead d).commitment)
  for line in (← IO.FS.lines (dir / "cases")) do
    let [name, a, b] := line.splitOn " " | throw <| IO.userError "invalid case"
    let left ← if a == "-" then pure none else some <$> load dir a
    let right ← load dir b
    let bridge ← readOptional (dir / s!"{name}.bridge")
    let v : Verifier IO := ⟨key.profile, d, verify key.profile (right :: left.toList)⟩
    let status ← receive v (left.map Sample.record) right.record bridge (dir / s!"{name}.head")
    let some old := left | IO.println s!"{name} {status}"; continue
    let result ← History.compare v old.record right.record bridge
    let reverse ← History.compare v right.record old.record bridge
    let mut fields := [name, status, verdict result, verdict reverse]
    if let some ev := evidence old.record right.record result then
      output (dir / s!"{name}.evidence") ev
      let replay ← History.compare v ev.first ev.second (ev.bridge.map toArray)
      let alone ← History.compare v ev.first ev.second
      fields := fields ++ [verdict replay, verdict alone]
    IO.println (String.intercalate " " fields)
