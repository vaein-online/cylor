/-
Read the binary cases produced by model/test_records.py. Only the test
manifest and the decoded field summaries use text.
-/
import Cylor.HistoryRecords

open Cylor Cylor.Wire

private def check (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw <| IO.userError reason

private def layouts : IO Unit := do
  for code in List.range 256 do
    let p := Profile.ofByte ⟨code % 256, Nat.mod_lt _ (by decide)⟩
    let s := p.sizes
    check ((xmssKey p).size == 132 && (descriptor p).size == s.descriptor &&
      (publicKey p).size == s.publicKey && (xmssSignature p).size == s.xmss &&
      (childRecord p).size == 68 + s.descriptor + s.xmss &&
      (messageRecord p).size == 68 + s.xmss && (signature p).size == s.signature &&
      (historyPackage p).size == s.package && (skipEntry p).size == s.skip)
      s!"profile {code} layout"

private def path (xs : List Nat) := String.intercalate "." (xs.map toString)

private def checked (name : String) (data : Bytes) (c : Codec α)
    (describe : α → IO String) : IO String := do
  let some x := c.decode data | return "reject"
  check (c.encode x == some data) s!"{name} re-encoding"
  return "ok " ++ (← describe x)

private def runCase (name kind : String) (p : Profile) (count : Nat) (data : Bytes) :
    IO String := do
  match kind with
  | "key" =>
    let some key := TrustedKey.decode data | return "reject"
    check (key.encode == some data) s!"{name} key re-encoding"
    let short := {key.body.root with blocks := key.body.root.blocks.drop 1}
    check ((publicKey key.profile).encode {key.body with root := short}).isNone
      s!"{name} serialized a missing key block"
    return s!"ok {key.profile.toByte.val}"
  | "descriptor" => checked name data (descriptor p) fun d => pure (toString d.blocks.length)
  | "child" => checked name data (childRecord p) fun x => do
    let wrong := {x.sig with leaf := x.sig.leaf ^^^ 1}
    check ((childRecord p).encode {x with sig := wrong}).isNone s!"{name} leaf mismatch"
    return s!"{x.position} {x.sig.leaf}"
  | "message" => checked name data (messageRecord p) fun x => do
    check ((messageRecord p).encode {x with disclosure := []}).isNone s!"{name} no disclosure"
    return s!"{x.position} {x.sig.leaf}"
  | "signature" => checked name data (signature p) fun s => do
    unless s.children.isEmpty do
      check ((signature p).encode {s with children := []}).isNone s!"{name} wrong depth"
    let bad := {s.message with position := p.width}
    check ((signature p).encode {s with message := bad}).isNone s!"{name} invalid digit"
    return path s.address
  | "package" => checked name data (historyPackage p) fun x => do
    check ((historyPackage p).encode {x with index := 2^384}).isNone s!"{name} U384 overflow"
    return s!"{x.index} {path x.sig.address}"
  | "skip" => checked name data (skipEntry p) fun x => do
    check ((skipEntry p).encode {x with address := x.address.drop 1}).isNone s!"{name} depth"
    return path x.address
  | "bridge" =>
    -- Collect just for this test to check serialization and entry order.
    let some rev := foldBridge p count data (fun acc x => x :: acc) [] | return "reject"
    let xs := rev.reverse
    check (((skipEntry p).many count).encode xs == some data) s!"{name} bridge re-encoding"
    return String.intercalate " " ("ok" :: xs.map (fun x => path x.address))
  | _ => throw <| IO.userError s!"unknown record type {kind}"

def main (args : List String) : IO Unit := do
  layouts
  let [dir] := args | throw <| IO.userError "expected the fixture directory"
  let root := System.FilePath.mk dir
  for row in ← IO.FS.lines (root / "cases.tsv") do
    let [name, code, kind, count, _] := row.splitOn "\t" | throw <| IO.userError row
    let some code := code.toNat? | throw <| IO.userError row
    if h : code < 256 then
      let data := ofArray (← IO.FS.readBinFile (root / name))
      let result ← runCase name kind (.ofByte ⟨code, h⟩) count.toNat! data
      IO.println s!"{name} {result}"
    else throw <| IO.userError row
