/-
Test driver for test_wire.py. Only the transport to the test uses text.
Each history output is the exact frame before any hash operation.
-/
import Cylor.HistoryFrames

open Cylor Cylor.Wire

private def check (ok : Bool) (where_ : String) : IO Unit := do
  unless ok do throw <| IO.userError where_

private def need (o : Option α) (where_ : String) : IO α := do
  let some x := o | throw <| IO.userError s!"{where_} unexpectedly rejected"
  return x

private def hexDigit (d : Nat) := Char.ofNat (if d < 10 then 48+d else 87+d)

private def hex (xs : Bytes) : String :=
  String.mk (xs.flatMap fun b => [hexDigit (b.val/16), hexDigit (b.val%16)])

private def pattern (n : Nat) (f : Nat → Nat) : Bytes :=
  (List.range n).map fun i => ⟨f i % 256, Nat.mod_lt _ (by decide)⟩

private def domain : History.Domain := ⟨pattern 64 id, [65, 0, 128, 255, 0], id⟩
private def before := pattern 64 (fun i => 255-i)
private def digest := pattern 64 (fun i => 17*i)
private def document := pattern 257 id

private def checkFrame (tag : String) (bytes : Bytes) : IO Unit := do
  let (label, xs) ← need (decodeFrame (ofArray (toArray bytes))) tag
  check (encodeFrame label xs == some bytes) s!"{tag}: re-encoding"
  check (decodeFrame bytes.dropLast == none) s!"{tag}: truncated field"
  check (decodeFrame (bytes ++ [0]) == none) s!"{tag}: trailing byte"

private def primitives : IO Unit := do
  for w in [UIntSize.u8, .u32, .u64, .u384] do
    let limit := 256 ^ w.bytes
    for n in [0, 1, 127, limit / 2, limit - 1] do
      let tag := s!"U{8*w.bytes} {n}"
      let bytes ← need (encodeUInt w n) tag
      check (decodeUInt w bytes == some n) s!"{tag}: decode"
      check (decodeUInt w bytes.dropLast == none) s!"{tag}: truncated"
      check (decodeUInt w (bytes ++ [0]) == none) s!"{tag}: trailing"
      IO.println s!"I {w.bytes} {n} {hex bytes}"
    check (encodeUInt w limit == none) s!"U{8*w.bytes}: first overflow"
  for x in [[], domain.app, document] do
    let bytes ← need (encodeField x) "field"
    check (finish readField bytes == some x) "field round trip"
    check (finish readField bytes.dropLast == none) "short field"
    check (finish readField (bytes ++ [0]) == none) "extra field byte"
  check (finish readField (be 8 (256^8-1) ++ [0]) == none) "oversized U64 length"
  let start := B marker ++ B []
  check (decodeFrame (start ++ be 4 (256^4-1)) == none) "oversized U32 count"
  check (decodeFrame (start ++ be 4 0 ++ B []) == none) "undeclared field"
  check (decodeFrame (B [0] ++ B [] ++ be 4 0) == none) "wrong marker"
  let empty ← need (encodeFrame [] []) "empty frame"
  check (decodeFrame empty == some ([], [])) "empty frame"
  for (d, b) in [(0, 512), (17, 1024), (1, 0), (1, 256), (1, 513), (1, 2^25)] do
    check ((Profile.ofDimensions d b).isNone) s!"invalid depth {d} or width {b}"
  check ((Profile.decode []).isNone && (Profile.decode [0, 0]).isNone) "profile length"

private def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, k => digits b n (k / b) ++ [k % b]

private def sample (p : Profile) (k : Nat) : IO Unit := do
  let tag := s!"profile {p.toByte.val}, index {k}"
  let path := digits p.width p.depth k
  let a ← need (p.encodePath p.depth path) tag
  check (finish (p.readPath p.depth) a == some path) s!"{tag}: path"
  check (finish (p.readPath p.depth) a.dropLast == none) s!"{tag}: short path"
  check (finish (p.readPath p.depth) (a ++ [0]) == none) s!"{tag}: extra path byte"
  let x ← need (publicationContext p domain k before) s!"{tag}: context"
  let doc ← need (documentFrame domain x document) s!"{tag}: document"
  let step ← need (stepFrame p domain k before path digest) s!"{tag}: step"
  checkFrame s!"{tag}: context" x
  checkFrame s!"{tag}: document" doc
  checkFrame s!"{tag}: step" step
  IO.println s!"V {p.toByte.val} {k} {hex x} {hex doc} {hex step}"

private def profileChecks (p : Profile) : IO Unit := do
  let code := p.toByte.val
  let d := p.depth
  let b := p.width
  let h := height b
  let s := p.sizes
  check (Profile.ofDimensions d b == some p) s!"profile {code}: dimensions"
  check (p.encodePath 0 [] == some []) s!"profile {code}: root path"
  check (p.encodePath 1 [b] == none) s!"profile {code}: digit limit"
  check (finish (p.readPath 1) (be 4 b) == none) s!"profile {code}: invalid digit"
  check (p.encodePath (d+1) (List.replicate (d+1) 0) == none) s!"profile {code}: depth"
  check (p.encodePath d [] == none) s!"profile {code}: short address"
  check (p.encodeIndex p.capacity == none) s!"profile {code}: terminal index"
  check (p.bridgeFits 2 (2*s.skip) && !p.bridgeFits 2 (2*s.skip+1) &&
    !p.bridgeFits p.capacity 0) s!"profile {code}: bridge length"
  let dims := [code, d, b, h, 2^h, keys b, p.capacity, s.publicKey, s.signature,
    s.descriptor, s.xmss, s.address, s.package, s.skip]
  IO.println ("D " ++ String.intercalate " " (dims.map toString))
  for k in [0, p.capacity / 2, p.capacity - 1] do sample p k

def main : IO Unit := do
  primitives
  let p := Profile.ofByte 0x22
  check ((stepFrame p domain 0 before [0, 0, 9] digest).isSome) "skipped positions"
  check ((stepFrame p domain 0 before [0, 0] digest).isNone) "short history path"
  check ((stepFrame p domain 0 before [0, 0, 0] digest.dropLast).isNone) "digest length"
  check ((publicationContext p domain 0 before.dropLast).isNone) "commitment length"
  check ((documentFrame {domain with root := []} [] document).isNone) "root length"
  for i in List.range 256 do
    let bytes ← need (encodeUInt .u8 i) "profile"
    let profile ← need (Profile.decode bytes) "profile decode"
    profileChecks profile
