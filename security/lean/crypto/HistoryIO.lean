/- Line protocol shared by the in-memory and local history test benches. -/
import CylorHistory

namespace Cylor.HistoryIO

open Crypto Wire Host

def requireSome (x : Option α) (msg : String) : IO α :=
  match x with
  | some a => pure a
  | none => throw <| IO.userError msg

def hexDigit (n : Nat) : Char := "0123456789abcdef".get ⟨n⟩

def hex (bytes : Bytes) : String :=
  String.mk (bytes.flatMap fun b => [hexDigit (b.val / 16), hexDigit (b.val % 16)])

/-- A loop, so that a long package needs no deep stack. -/
def unhex (s : String) : Option Bytes := do
  if s == "-" then return []
  let value (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let digits := s.toList.toArray
  guard (digits.size % 2 == 0)
  let mut bytes : Array Byte := Array.mkEmpty (digits.size / 2)
  for i in [0:digits.size / 2] do
    bytes := bytes.push (Fin.ofNat' 256 ((← value digits[2 * i]!) * 16 + (← value digits[2 * i + 1]!)))
  return bytes.toList

def digits (address : List Nat) : String := "/".intercalate (address.map toString)

def number (s : String) : IO Nat := requireSome s.toNat? "expected a number"

def bytes (s : String) : IO Bytes := requireSome (unhex s) "expected hex"

/-- `-` is no bridge. `.` is a bridge of no bytes. -/
def bridge (s : String) : IO (Option ByteArray) :=
  if s == "-" then pure none else if s == "." then pure (some .empty)
  else (some ∘ toArray) <$> bytes s

def published : Published → String
  | .package bytes => s!"package {hex bytes}"
  | .conflict => "conflict"
  | .refused => "refused"
  | .exhausted => "exhausted"
  | .storageError => "storage-error"
  | .lostOwnership => "lost-ownership"
  | .closed => "closed"
  | .failed reason => s!"failed {reason}"

def signed : Reply → String
  | .signature sig => s!"signature {hex sig}"
  | .exhausted => "exhausted"
  | .refused => "refused"
  | .storageError => "storage-error"
  | .lostOwnership => "lost-ownership"
  | .closed => "closed"
  | .failed reason => s!"failed {reason}"

def verdict : Reader.Decision → String
  | .accept .linked _ => "linked"
  | .accept .bridged _ => "bridged"
  | .accept .adopted _ => "adopted"
  | .conflict _ => "conflict"
  | .reject .invalid => "invalid"
  | .reject .impossible => "impossible"
  | .reject .authentic => "authentic"
  | .reject .gap => "gap"
  | .reject .badBridge => "bad_bridge"
  | .reject .incomplete => "incomplete"
  | .reject .old => "old"
  | .reject .stale => "stale"
  | .reject .adoptionError => "adoption_error"

def stateLine (R : HistoryReader) (c : Reader.Checkpoint) (image : Nat) : String :=
  let head := Reader.head R.frame c
  let adopted := match c.adoptedAt with
    | some k => toString k
    | none => "-"
  let skipped := if c.skipped.isEmpty then "-"
    else ",".intercalate (c.skipped.map fun (a, b) => s!"{a}:{b}")
  s!"state {head.count} {hex head.commitment} {head.nextOrdinal} " ++
    s!"{Reader.verifiedPrefix R.frame c} {if Reader.complete R.frame c then 1 else 0} " ++
    s!"{adopted} {skipped} {image}"

end Cylor.HistoryIO
