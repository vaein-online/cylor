/-
Test adapter for test_publisher.py. The Python run supplies opaque signer
records and a finite SHA3-512 table indexed by the full input bytes.
Lean chooses the calls and frames and constructs its own archive.
-/
import Cylor.Publisher

open Cylor Cylor.Publisher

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

private def fixed (x : String) : IO (Signing.Fixed 64) := do
  let data := bytes x
  if h : data.length = 64 then return ⟨data, h⟩
  throw <| IO.userError "expected 64 bytes"

private def outcome : String → IO Write
  | "ack" => pure .acknowledged
  | "old" => pure (.uncertain false)
  | "new" => pure (.uncertain true)
  | _ => throw <| IO.userError "unknown outcome"

private def command : List String → IO Command
  | ["publish", app, k, m, w] => do
    return .submit (.publish (bytes app) k.toNat! (bytes m)) (← outcome w)
  | ["plain", x, m, w] => do return .submit (.plain ⟨bytes x, bytes m⟩) (← outcome w)
  | ["invoke", record] => pure (.invoke (bytes record))
  | ["finish", w] => do return .finish (← outcome w)
  | ["deliver"] => pure .deliver
  | ["read", app, k] => pure (.read (bytes app) k.toNat!)
  | ["interrupt"] => pure .interrupt
  | ["restart"] => pure .restart
  | _ => throw <| IO.userError "unknown command"

private def report : Report → String
  | .refused => "refused"
  | .conflict => "conflict"
  | .exhausted => "exhausted"
  | .reserved a => s!"reserved:{hex (pathEnc a)}"
  | .invoked ⟨a, none⟩ => s!"child:{hex (pathEnc a)}"
  | .invoked ⟨a, some req⟩ => s!"message:{hex (pathEnc a)}:{hex req.context}:{hex req.message}"
  | .activated => "activated"
  | .committed => "committed"
  | .stopped => "stopped"
  | .restarted => "restarted"
  | .plain sig => s!"plain:{hex sig}"
  | .published app k pkg => s!"published:{hex app}:{k}:{hex pkg}"
  | .recovered none => "missing"
  | .recovered (some (pkg, skip)) => s!"recovered:{hex pkg}:{hex skip}"

private def active (path cert : Bytes) : Allocator.Branch → List String
  | .next n => [s!"active:{hex path}:{n}:{hex cert}"]
  | .active i childCert child =>
    s!"active:{hex path}:{i+1}:{hex cert}" :: active (path ++ be 4 i) childCert child

private def snapshot (apps : List Bytes) (s : State) :=
  let rows := apps.flatMap fun app => (s.book app).map fun r =>
    s!"row:{hex app}:{hex (be 48 r.k)}:{hex r.commitment}:{hex r.package}:{hex r.skip}"
  active [] [] s.phase.stored ++ rows

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut table : List (Bytes × Signing.Fixed 64) := []
  let mut config : Option Config := none
  let mut apps := []
  let mut s := initial
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match line.trim.splitOn " " with
    | ["hash", x, y] => table := (bytes x, ← fixed y) :: table
    | ["root", code, root, a, b] =>
      let root ← fixed root
      let _ : Inhabited (Signing.Fixed 64) := ⟨root⟩
      let hash := fun x => match table.lookup x with
        | some y => y
        | none => panic! "unknown SHA3-512 input"
      config := some ⟨.ofByte ⟨code.toNat! % 256, Nat.mod_lt _ (by decide)⟩, root, hash⟩
      apps := [bytes a, bytes b]
      s := initial
      table := []
    | fields =>
      let some cfg := config | throw <| IO.userError "no root"
      let cmd ← command fields
      let (t, out) := step cfg s cmd
      if let .invoke _ := cmd then
        let some call := pending cfg s | throw <| IO.userError "missing reservation"
        unless out == .invoked call && (pending cfg t).isNone do
          throw <| IO.userError "invocation disagrees with pending call"
      IO.println (String.intercalate " " (report out :: snapshot apps t))
      s := t
