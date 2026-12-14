/-
Test adapter for test_reader.py. Python supplies actual v3 verification
outcomes for exact records and SHA3-512 results indexed by full frames.
All state, decisions, bridge walks and coverage come from Lean.
-/
import Cylor.Reader
import Cylor.Publisher
import Cylor.Bridge

open Cylor Cylor.Reader

private def hexDigit (d : Nat) := Char.ofNat (if d < 10 then 48+d else 87+d)

private def hex (xs : Bytes) : String :=
  String.mk (xs.flatMap fun b => [hexDigit (b.val/16), hexDigit (b.val%16)])

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toNat - 87

private def decode (acc : Bytes) : List Char → Bytes
  | [] => acc.reverse
  | a :: b :: rest =>
    let n := digit a * 16 + digit b
    decode (⟨n % 256, Nat.mod_lt _ (by decide)⟩ :: acc) rest
  | [_] => panic! "odd hex length"

private def bytes (x : String) := decode [] x.toList

private def bridgeText : Option Bytes → String
  | none => "-"
  | some b => "x" ++ hex b

private def endpoint (p : Wire.Profile) (d : History.Domain) (r : Record) (verified : String) :
    IO (Option Endpoint) := do
  if verified == "-" then return none
  let some pkg := (Wire.historyPackage p).decode r.package
    | throw <| IO.userError "failed to parse a verified package"
  let a := pkg.sig.address
  let n := History.ordinal p a
  unless n == verified.toNat! do throw <| IO.userError "address differs from v3 verification"
  let digest := Publisher.digest d pkg.index pkg.before r.document
  let c := d.hash (History.stepInput d pkg.index pkg.before ⟨pathEnc a, digest⟩)
  return some ⟨pkg.index, pkg.before, c, n⟩

private def verdict : Decision → String
  | .accept .linked _ => "linked"
  | .accept .bridged _ => "bridged"
  | .accept .adopted _ => "adopted"
  | .reject .invalid => "invalid"
  | .reject .impossible => "impossible"
  | .reject .authentic => "authentic"
  | .reject .gap => "gap"
  | .reject .badBridge => "bad_bridge"
  | .reject .incomplete => "incomplete"
  | .reject .adoptionError => "adoption_error"
  | .reject .stale => "stale"
  | .reject .old => "old"
  | .conflict _ => "conflict"

private def snapshot (cfg : Config) (c : Checkpoint) (name : Record → String)
    (log : List Evidence) : String :=
  let h := head cfg c
  let start := c.adoptedAt.map toString |>.getD "-"
  let gaps := c.skipped.map fun (a,b) => s!"gap:{a}-{b}"
  let kept := (save cfg c).records.map fun r => "kept:" ++ name r
  let conflicts := log.map fun e => s!"conflict:{name e.first}:{name e.second}:{bridgeText e.bridge}"
  String.intercalate " " ([toString h.count, hex h.commitment, toString h.nextOrdinal,
    start, toString (verifiedPrefix cfg c), toString (complete cfg c)] ++ gaps ++ kept ++ conflicts)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected the fixture directory"
  let root := System.FilePath.mk dir
  let key := Wire.ofArray (← IO.FS.readBinFile (root / "pk"))
  let some pk := Wire.TrustedKey.decode key | throw <| IO.userError "invalid public key"
  let mut hashes : List (Bytes × Bytes) := []
  let mut records : List (String × Record) := []
  let mut signed : List (Record × Endpoint) := []
  let mut config : Option Config := none
  let mut c := initial
  let mut log := []
  for line in ← IO.FS.lines (root / "cases") do
    match line.splitOn " " with
    | ["hash", input, output] => hashes := (bytes input, bytes output) :: hashes
    | ["domain", digest, app] =>
      let hash := fun input => match hashes.lookup input with
        | some h => h
        | none => panic! "missing SHA3-512 frame"
      let d : History.Domain := ⟨bytes digest, bytes app, hash⟩
      for row in ← IO.FS.lines (root / "records") do
        let [id, doc, verified] := row.splitOn " " | throw <| IO.userError row
        let record := Record.ofBytes (bytes doc) (Wire.ofArray (← IO.FS.readBinFile (root / id)))
        records := (id, record) :: records
        if let some e ← endpoint pk.profile d record verified then
          signed := (record, e) :: signed
      config := some ⟨⟨key, d.app, false⟩, Publisher.genesis d, signed.lookup,
        History.checkBridge pk.profile d⟩
    | command =>
      let some base := config | throw <| IO.userError "missing domain"
      let mut cfg := base
      let name := fun r => match records.find? (fun item => item.2 == r) with
        | none => panic! "unknown record"
        | some pair => pair.1
      let mut status := ""
      match command with
      | ["create", policy] =>
        cfg := { cfg with scope.archive := policy == "archive" }
        config := some cfg
        c := initial
        log := []
        status := "created"
      | ["reopen"] =>
        let stored := save cfg c
        for wrong in [{cfg.scope with archive := !cfg.scope.archive},
                      {cfg.scope with key := []}, {cfg.scope with app := []}] do
          unless (reopen {cfg with scope := wrong} stored).isNone do
            throw <| IO.userError "opened under wrong scope"
        unless stored.records.isEmpty || (reopen {cfg with verify := fun _ => none} stored).isNone do
          throw <| IO.userError "reopened after signature rejection"
        let some restored := reopen cfg stored | throw <| IO.userError "cannot reopen"
        c := restored
        status := "reopened"
      | ["receive", id, data, adopt, full] =>
        let some r := records.lookup id | throw <| IO.userError line
        let proof := if data == "-" then none else some (bytes (data.drop 1))
        let (next, out) := receive cfg c r ⟨proof, adopt == "1", full == "1"⟩
        c := next
        status := verdict out
        if let .conflict e := out then log := log ++ [e]
      | _ => throw <| IO.userError line
      IO.println s!"{status} {snapshot cfg c name log}"
