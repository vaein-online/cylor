/- Native driver for offline verification. Every input here is public. -/
import CylorOpenSSL
import Cylor.Verify

open Cylor Cylor.Crypto Cylor.Wire

private def number (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw <| IO.userError "expected a number"

/-- A field is a decimal byte count on a line, then that many raw bytes. -/
private def field : IO ByteArray := do
  let input ← IO.getStdin
  let n ← number (← input.getLine).trim
  let mut bytes := ByteArray.empty
  while bytes.size < n do
    let chunk ← input.read (n - bytes.size).toUSize
    if chunk.isEmpty then throw <| IO.userError "short test input"
    bytes := bytes ++ chunk
  return bytes

/-- The OpenSSL provider, counting each digest call. -/
private def counting (sha512 sha3 : IO.Ref Nat) : Hashes IO where
  sha512 input := do
    sha512.modify (· + 1)
    openSSL.sha512 input
  sha3_512 input := do
    sha3.modify (· + 1)
    openSSL.sha3_512 input

/-- One case is four fields: pinned key, context, message, signature.
One answer line: the verdict, then the SHA-512 and SHA3-512 call counts. -/
private def case : IO Unit := do
  let key := ofArray (← field)
  let context := ofArray (← field)
  let message := ofArray (← field)
  let signature := ofArray (← field)
  let sha512 ← IO.mkRef 0
  let sha3 ← IO.mkRef 0
  let verdict ← match ← V3.verify (counting sha512 sha3) key context message signature with
    | some address => pure (" ".intercalate ("valid" :: address.map toString))
    | none => pure "invalid"
  IO.println s!"{verdict};{← sha512.get};{← sha3.get}"

def main (args : List String) : IO Unit := do
  match args with
  | [count] => for _ in [:(← number count)] do case
  | _ => throw <| IO.userError "usage: checkVerify <number of cases>"
