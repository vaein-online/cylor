/-
Isolated timings on throwaway material: no store, no allocator session,
no line protocol. `xmss` signs at leaves that it picks itself, so it is a
fixture. Never give it a seed that signs anything else.

Each reply line is `series NAME PER NS...`: one sample covers `PER`
operations and takes that many nanoseconds. Time the process spent ready
but waiting for a processor is taken out, so other work on the machine
does not count. `memory NAME KIB` is the resident set while the named
object is alive.
-/
import HistoryIO
import CylorOpenSSL

open Cylor Cylor.Crypto Cylor.Wire Cylor.HistoryIO

private def usage := "cylorBench digests|links BATCHES PER | leaves COUNT
cylorBench trees|xmss|checkpoints PROFILE COUNT
  (64-byte hex seed on the first line of stdin)
cylorBench v3 COUNT    (stdin lines: KEY CONTEXT DOCUMENT SIGNATURE, hex, - for empty)
cylorBench codec BYTES COUNT"

/-- Nanoseconds this process was ready to run and had no processor. -/
private def waited : IO Nat := do
  let fields := (← IO.FS.readFile "/proc/self/schedstat").splitOn " "
  requireSome (fields[1]? >>= String.toNat?) "no scheduler statistics"

/-- Elapsed nanoseconds, less the time other work held the processor.
Both readings of that time lie inside the elapsed span, so nothing is
taken out that the span does not cover. What the two readings cost stays
in: a few microseconds per sample. -/
private def clock (act : IO α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let before ← waited
  let x ← act
  let after ← waited
  let elapsed := (← IO.monoNanosNow) - start
  return (x, elapsed - (after - before))

/-- Run `act` `n` times and keep the last result. -/
private def again (n : Nat) (act : IO α) : IO α := do
  for _ in [1:n] do discard act
  act

private def report (name : String) (per : Nat) (ns : Array Nat) : IO Unit := do
  IO.println (" ".intercalate (["series", name, toString per] ++ ns.toList.map toString))
  (← IO.getStdout).flush

private def resident (name : String) : IO Unit := do
  let status ← IO.FS.readFile "/proc/self/status"
  let some line := (status.splitOn "\n").find? (·.startsWith "VmRSS:")
    | throw <| IO.userError "no VmRSS"
  let kib := (line.splitOn " ").filter (·.all Char.isDigit) |>.filter (· ≠ "")
  IO.println s!"memory {name} {kib.headD "0"}"

private def stdinBytes : IO Bytes := do
  bytes (← (← IO.getStdin).getLine).trim

private def bounded (n limit : Nat) : IO (Fin limit) :=
  if h : n < limit then pure ⟨n, h⟩ else throw <| IO.userError "out of bounds"

private def iterate (n : Nat) (x : Digest64) (f : Digest64 → IO Digest64) : IO Digest64 := do
  let mut x := x
  for _ in [:n] do x ← f x
  return x

/-- The provider alone, on the input lengths of the XMSS `PRF` (160
bytes), `F` (192) and `H` (256), and of one disclosure link of a bottom
slot of `0x22` (210). -/
private def digestCalls (seed : Digest64) (batches per : Nat) : IO Unit := do
  for (name, prefixSize, hash) in [("sha512-160", 96, openSSL.sha512),
      ("sha512-192", 128, openSSL.sha512), ("sha512-256", 192, openSSL.sha512),
      ("sha3-512-210", 146, openSSL.sha3_512)] do
    let pad := ByteArray.mk (Array.mkArray prefixSize 0)
    let mut x := seed
    let mut out := #[]
    for _ in [:batches] do
      let (y, ns) ← clock (iterate per x fun d => hash (pad ++ d.val))
      x := y
      out := out.push ns
    report name per out

/-- Disclosure links of one bottom slot of `0x22`, framing included. -/
private def links (seed : Digest64) (batches per : Nat) : IO Unit := do
  let p := Profile.ofByte 0x22
  let slot ← requireSome (V3.slot? p [0, 0]) "slot"
  let prk ← V3.extract openSSL seed
  let id ← V3.instanceId openSSL p prk
  let mut x ← V3.tail openSSL prk slot
  let mut out := #[]
  for _ in [:batches] do
    let (y, ns) ← clock (Disclosure.forward (V3.link openSSL id slot) per x)
    x := y
    out := out.push ns
  report "link" per out

/-- The chain part of rebuilding the first bottom slot of a restarted
signer. The instance is already open. Include the tail and the endpoint,
exclude the Merkle trees. Only counts and times leave this process. -/
private def checkpoints (seed : Digest64) (profile count : Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let slot ← requireSome (V3.slot? p (List.replicate (p.depth - 1) 0)) "slot"
  let inst ← V3.Instance.derive openSSL p seed
  let mut times := #[]
  for _ in [:count] do
    let (c, ns) ← clock (inst.checkpoints openSSL slot)
    unless c.points.toArray.size * 32 == p.width do throw <| IO.userError "checkpoint count"
    times := times.push ns
  report "checkpoints" 1 times

/-- One XMSS leaf: 131 full WOTS+ chains and the L-tree. -/
private def leaves (seed : Digest64) (count : Nat) : IO Unit := do
  let sk ← openSSL.sha512 seed.val
  let pub ← openSSL.sha3_512 seed.val
  let mut out := #[]
  for i in [:count] do
    let q ← bounded i (2 ^ 20)
    let (_, ns) ← clock do
      Xmss.ltree openSSL pub q (← Wots.publicKey openSSL sk pub q)
    out := out.push ns
  report "leaf" 1 out

/-- One whole tree of the profile's height, first as key generation
builds it (the root only) and then as the signer does (every node kept).
Each repetition takes a new key. -/
private def trees (seed : Digest64) (profile count : Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let h := height p.width
  let first ← bounded 0 (keys p.width)
  let mut prk ← V3.extract openSSL seed
  let mut rootOnly := #[]
  let mut cached := #[]
  for _ in [:count] do
    prk ← openSSL.sha512 prk.val
    let (key, ns) ← clock (Xmss.deriveKey openSSL prk (V3.rootSlot p) first)
    rootOnly := rootOnly.push ns
    let (block, ns) ← clock (Xmss.generate openSSL prk (V3.rootSlot p) first)
    cached := cached.push ns
    resident s!"tree-cached-h{h}"
    unless (xmssKey p).put block.publicKey == (xmssKey p).put key do
      throw <| IO.userError "the two builds differ"
  resident "after-trees"
  report s!"tree-root-h{h}" 1 rootOnly
  report s!"tree-cached-h{h}" 1 cached

/-- XMSS alone on one cached block: sign a 300-byte input at a leaf this
fixture reserves for itself, then verify it. The leaves are spread over
the block and each is used once. -/
private def xmss (seed : Digest64) (profile count : Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let ds := Allocator.profile p.high p.low
  let prk ← V3.extract openSSL seed
  let block ← Xmss.generate openSSL prk (V3.rootSlot p) (← bounded 0 (keys p.width))
  let key ← requireSome ((xmssKey p).encode block.publicKey) "block key"
  let size := min p.width (2 ^ height p.width)
  unless 0 < count ∧ count ≤ size do throw <| IO.userError "count"
  let mut signing := #[]
  let mut verifying := #[]
  for j in [:count] do
    let q := j * (size / count)
    let input := be 8 j ++ List.replicate 292 0
    let state := (Allocator.step ds ⟨0, .idle (.next q)⟩ ⟨0, .reserve ⟨[], input⟩⟩).1
    let (sig, ns) ← clock (Xmss.signReserved openSSL block state 0 input)
    let sig ← requireSome sig "no signature at the reserved leaf"
    signing := signing.push ns
    let (ok, ns) ← clock (Xmss.verify openSSL p key q input sig)
    unless ok do throw <| IO.userError "XMSS signature did not verify"
    verifying := verifying.push ns
  report s!"xmss-sign-h{height p.width}" 1 signing
  report s!"xmss-verify-h{height p.width}" 1 verifying

/-- The whole v3 verifier on bytes already in memory. -/
private def v3 (count : Nat) : IO Unit := do
  let key ← stdinBytes
  let context ← stdinBytes
  let document ← stdinBytes
  let signature ← stdinBytes
  let mut out := #[]
  for _ in [:count] do
    let (address, ns) ← clock (V3.verify openSSL key context document signature)
    unless address.isSome do throw <| IO.userError "signature did not verify"
    out := out.push ns
  report "v3-verify" 1 out

/-- The line protocol's hex in both directions. One sample is 16 passes,
so that reading the clock is small next to it. -/
private def codec (size count : Nat) : IO Unit := do
  let passes := 16
  let mut data : Bytes := (List.range size).map (Fin.ofNat' 256 ·)
  let mut encoding := #[]
  let mut decoding := #[]
  for _ in [:count] do
    let source := data
    let (text, ns) ← clock (again passes (IO.lazyPure fun _ => hex source))
    encoding := encoding.push ns
    let (back, ns) ← clock (again passes (IO.lazyPure fun _ => unhex text))
    decoding := decoding.push ns
    data ← requireSome back "hex round trip"
  report "hex-encode" (size * passes) encoding
  report "hex-decode" (size * passes) decoding

def main (args : List String) : IO Unit := do
  match args with
  | ["v3", count] => v3 (← number count)
  | ["codec", size, count] => codec (← number size) (← number count)
  | [op, a, b] =>
    let (a, b) := (← number a, ← number b)
    let seed ← requireSome (digest? (toArray (← stdinBytes))) "expected a 64-byte hex seed"
    match op with
    | "digests" => digestCalls seed a b
    | "links" => links seed a b
    | "checkpoints" => checkpoints seed a b
    | "trees" => trees seed a b
    | "xmss" => xmss seed a b
    | _ => throw <| IO.userError usage
  | ["leaves", count] =>
    let seed ← requireSome (digest? (toArray (← stdinBytes))) "expected a 64-byte hex seed"
    leaves seed (← number count)
  | _ => throw <| IO.userError usage
