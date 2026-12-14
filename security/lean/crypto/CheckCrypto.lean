/- Native fixture driver. Only use with public test inputs. -/
import CylorOpenSSL
import Cylor.Setup
import TestHashes

open Cylor Cylor.Crypto Cylor.Wire

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

private def requireSome (x : Option α) (msg : String) : IO α :=
  match x with
  | some a => pure a
  | none => throw <| IO.userError msg

private def number (s : String) := requireSome s.toNat? "expected a number"

/-- Each fixture field is a decimal byte count on a line followed by raw
bytes. Short reads from the pipe do not delimit messages. -/
private def field : IO ByteArray := do
  let input ← IO.getStdin
  let n ← number (← input.getLine).trim
  let mut bytes := ByteArray.empty
  while bytes.size < n do
    let chunk ← input.read (n - bytes.size).toUSize
    ensure (!chunk.isEmpty) "short test input"
    bytes := bytes ++ chunk
  return bytes

private def readDigest (msg : String) : IO Digest64 := do
  requireSome (digest? (← field)) msg

private def emit (d : Digest64) : IO Unit := do
  (← IO.getStdout).write d.val

private def bounded (n limit : Nat) : IO (Fin limit) :=
  if h : n < limit then pure ⟨n, h⟩ else throw <| IO.userError "out of bounds"

private def seeds (profile block steps : Nat) (path : List Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let slot ← requireSome (V3.slot? p path) "invalid slot"
  let seed ← readDigest "master seed length"
  let t ← bounded block (keys p.width)
  ensure (steps ≤ p.width) "too many links"
  let prk ← V3.extract openSSL seed
  let id ← V3.instanceId openSSL p prk
  let tail ← V3.tail openSSL prk slot
  let ks ← V3.blockSeeds openSSL prk slot t
  let x ← Disclosure.forward (V3.link openSSL id slot) steps tail
  for d in [prk, id, tail, ks.skSeed, ks.skPrf, ks.pubSeed, x] do emit d

/-- Rebuild just one slot from the master seed. For the empty address
emit PK and R. Otherwise emit D(P) without constructing any ancestors. -/
private def setup (hashes : Hashes IO) (profile : Nat) (path : List Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let slot ← path.foldlM (init := V3.rootSlot p) fun parent i =>
    requireSome (V3.childSlot? parent i) "invalid child"
  let inst ← V3.Instance.derive hashes p (← readDigest "master seed length")
  let out ← IO.getStdout
  if path.isEmpty then
    let root ← requireSome (← inst.root hashes) "root encoding"
    let key ← requireSome (TrustedKey.decode root.bytes) "root decoding"
    ensure (key.profile == p && key.encode == some root.bytes) "root round trip"
    out.write (toArray root.bytes)
    emit root.identifier
  else
    let d ← inst.setup hashes slot
    let bytes ← requireSome ((descriptor p).encode d) "descriptor encoding"
    out.write (toArray bytes)

private def position (profile i : Nat) (path : List Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let slot ← requireSome (V3.slot? p path) "invalid slot"
  let d ← requireSome ((descriptor p).decode (ofArray (← field))) "invalid descriptor"
  let selected ← requireSome (V3.select? p d i) "invalid position"
  let key ← requireSome ((xmssKey p).encode selected.key) "key encoding"
  let inst ← V3.Instance.derive openSSL p (← readDigest "master seed length")
  let digit ← bounded i p.width
  let r ← inst.disclose openSSL slot digit
  let point ← requireSome (digest? (toArray d.endpoint)) "endpoint length"
  ensure (← V3.verifyDisclosure openSSL inst.id slot point digit r) "wrong endpoint"
  (← IO.getStdout).write (toArray (be 4 selected.block.val ++ be 4 selected.leaf.val ++ key))
  emit r

private def disclosures (profile first second : Nat) (path : List Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let slot ← requireSome (V3.slot? p path) "invalid slot"
  let i ← bounded first p.width
  let j ← bounded second p.width
  ensure (i < j) "expected increasing positions"
  let prk ← V3.extract openSSL (← readDigest "master seed length")
  let id ← V3.instanceId openSSL p prk
  let point ← V3.endpoint openSSL id slot prk
  let earlier ← V3.disclosure openSSL id slot prk i
  let later ← V3.disclosure openSSL id slot prk j
  let recovered ← Disclosure.forward (V3.link openSSL id slot) (j.val - i.val) later
  for d in [point, earlier, later, recovered] do emit d

private def verifyDisclosure (profile position : Nat) (path : List Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let slot ← requireSome (V3.slot? p path) "invalid slot"
  let i ← bounded position p.width
  let id ← readDigest "instance length"
  let point ← readDigest "endpoint length"
  let r ← readDigest "disclosure length"
  let ok ← V3.verifyDisclosure openSSL id slot point i r
  (← IO.getStdout).write ⟨#[if ok then 1 else 0]⟩

/-- Algorithm 5 at a caller-selected leaf exists only in this fixture.
Never run the driver with real key material. -/
private def wots (q : Wots.Leaf) : IO Unit := do
  let sk ← readDigest "secret seed length"
  let pub ← readDigest "public seed length"
  let ds := Wots.digits (← readDigest "digest length")
  let sig ← Wots.elements fun j => do
    let x ← Wots.chainStart openSSL sk pub q j
    Wots.chain openSSL pub q j x 0 ds[j.val].val (by omega)
  let pk ← Wots.publicKey openSSL sk pub q
  let out ← IO.getStdout
  out.write ⟨ds.toArray.map fun d => d.val.toUInt8⟩
  out.write (Wots.toBytes sig)
  out.write (Wots.toBytes pk)

private def reconstruct (q : Wots.Leaf) : IO Unit := do
  let pub ← readDigest "public seed length"
  let digest ← readDigest "digest length"
  let sig ← requireSome (Wots.fromBytes? (← field)) "WOTS+ signature length"
  let pk ← Wots.reconstruct openSSL pub q digest sig
  (← IO.getStdout).write (Wots.toBytes pk)

/-- Capture the actual inputs and outputs of every SHA-512 call in
Algorithm 4, including the reference expansion. Public fixtures only. -/
private def wotsTrace (q : Wots.Leaf) : IO Unit := do
  let sk ← readDigest "secret seed length"
  let pub ← readDigest "public seed length"
  let out ← IO.getStdout
  let traced : Hashes IO := { openSSL with sha512 := fun input => do
    let d ← openSSL.sha512 input
    out.write input
    emit d
    return d }
  discard <| Wots.publicKey traced sk pub q

private def xmssVerify (profile q : Nat) : IO Unit := do
  let p := Profile.ofByte (← bounded profile 256)
  let pk := ofArray (← field)
  let input := ofArray (← field)
  let sig := ofArray (← field)
  let ok ← Xmss.verify openSSL p pk q input sig
  if ok then
    for (bytes, roundtrip) in [
      (pk, ((xmssKey p).decode pk).bind (xmssKey p).encode),
      (sig, ((xmssSignature p).decode sig).bind (xmssSignature p).encode)] do
      ensure (roundtrip == some bytes) "XMSS serialization"
  (← IO.getStdout).write ⟨#[if ok then 1 else 0]⟩

open Cylor.Allocator

/-- Public primitive fixtures. Simulate a previously activated child and
skips to the two ends of its second block. Inputs are opaque to XMSS. -/
private def xmssBlock : IO Unit := do
  let p := Profile.ofByte 0x12
  let ds := profile p.high p.low
  let slot ← requireSome (V3.slot? p [17]) "invalid slot"
  let prk ← V3.extract openSSL (← readDigest "master seed length")
  let block ← Xmss.generate openSSL prk slot (← bounded 1 (keys p.width))
  let pk ← requireSome ((xmssKey p).encode block.publicKey) "invalid public key"
  let reserve := fun parent i input =>
    (step ds ⟨0, .idle (.active parent [] (.next i))⟩ ⟨0, .reserve ⟨[], input⟩⟩).1
  -- No digest may run without the right reservation.
  let failed : Hashes IO := { openSSL with sha512 := fun _ => throw (IO.userError "hash failure") }
  for (state, epoch) in [(initial, 0), (reserve 17 1024 [], 1), (reserve 18 1024 [], 0),
        (reserve 17 1023 [], 0), (reserve 17 2048 [], 0)] do
    ensure (← Xmss.signReserved failed block state epoch []).isNone "unreserved signing"
  let out ← IO.getStdout
  out.write (toArray pk)
  for q in [0, 1023] do
    let input := ofArray (← field)
    let s := reserve 17 (1024+q) input
    let sig ← requireSome (← Xmss.signReserved openSSL block s 0 input) "missing signature"
    let (signed, report) := step ds s ⟨0, .invoke sig⟩
    ensure (report == .invoked ⟨[17, 1024+q], some ⟨[], input⟩⟩) "wrong XMSS call"
    ensure (← Xmss.signReserved failed block signed 0 input).isNone "signed twice"
    out.write (toArray sig)
  -- Inject a provider failure on another reserved leaf. Abort the call
  -- and recover with the next position, without any output for the failure.
  let s := reserve 17 1025 []
  let .error err ← (Xmss.signReserved failed block s 0 []).toBaseIO
    | throw <| IO.userError "missing signing failure"
  ensure (err.toString == "hash failure") "unexpected signing failure"
  let stopped := (step ds s ⟨0, .interrupt⟩).1
  let recovered := (step ds stopped ⟨1, .recover⟩).1
  ensure ((step ds recovered ⟨1, .reserve ⟨[], []⟩⟩).2 == .reserved [17, 1026])
    "reused interrupted XMSS leaf"

/-- Rebuild block zero at each slot in the published v3 vector. The
framed inputs come from the independent model's three public triples. -/
private def xmssPublished : IO Unit := do
  let p := Profile.ofByte 0x22
  let ds := profile p.high p.low
  let prk ← V3.extract openSSL (← readDigest "master seed length")
  let out ← IO.getStdout
  let mut state := initial
  for path in [[], [0], [0, 0]] do
    let slot ← requireSome (V3.slot? p path) "invalid slot"
    let block ← Xmss.generate openSSL prk slot (← bounded 0 (keys p.width))
    let key ← requireSome ((xmssKey p).encode block.publicKey) "invalid public key"
    let input := ofArray (← field)
    let (reserved, report) := step ds state ⟨0, .reserve ⟨ofArray "example".toUTF8, be 4 0⟩⟩
    ensure (report == .reserved (path ++ [0])) "wrong vector position"
    let sig ← requireSome (← Xmss.signReserved openSSL block reserved 0 input) "vector signing"
    out.write (toArray key)
    out.write (toArray sig)
    -- Only the allocator's position matters here. The signature stands
    -- in for the opaque record until the full Cylor signer is connected.
    let signed := (step ds reserved ⟨0, .invoke sig⟩).1
    state := (step ds signed ⟨0, .finish⟩).1

/-- Test the pre-XMSS failure path with the actual allocator. There is no
signer here. A failed preparation must interrupt before invoke or finish. -/
private def failedPreparation (p : Profile) (prepare : IO Digest64) : IO Unit := do
  let ds := profile p.high p.low
  let (reserved, report) := step ds initial ⟨0, .reserve ⟨[], [0, 255]⟩⟩
  ensure (report == .reserved [0]) "did not reserve position zero"
  let .error err ← prepare.toBaseIO
    | throw <| IO.userError "expected provider failure after reservation"
  ensure (err.toString.startsWith "OpenSSL digest failed") "unexpected error"
  let (stopped, result) := step ds reserved ⟨0, .interrupt⟩
  ensure (result == .stopped && stopped.phase.stored == .next 1) "reservation rolled back"
  ensure ((step ds stopped ⟨1, .finish⟩).2 == .refused) "released a record on failure"
  let (recovered, recovery) := step ds stopped ⟨1, .recover⟩
  ensure (recovery == .recovered) "recovery failed"
  ensure ((step ds recovered ⟨1, .resend⟩).2 == .cached []) "installed a failed certificate"
  ensure ((step ds recovered ⟨1, .reserve ⟨[], [0, 255]⟩⟩).2 == .reserved [1])
    "reused a failed position"

private def checkFailure : IO Unit := do
  let seed ← requireSome (digest? (← field)) "test seed"
  failedPreparation (Profile.ofByte 0x00) (V3.extract openSSL seed)
  let p := Profile.ofByte 0x10
  failedPreparation p (V3.link openSSL seed (V3.rootSlot p) seed)

def main (args : List String) : IO Unit := do
  match args with
  | ["xmss-published"] => xmssPublished
  | ["xmss-block"] => xmssBlock
  | ["xmss-verify", p, q] => xmssVerify (← number p) (← number q)
  | ["failure"] => checkFailure
  | ["wots", q] => wots (← bounded (← number q) (2 ^ 20))
  | ["wots-reconstruct", q] => reconstruct (← bounded (← number q) (2 ^ 20))
  | ["wots-trace", q] => wotsTrace (← bounded (← number q) (2 ^ 20))
  | ["expand", length] =>
    let out ← openSSL.expand (← field) (← field) (← number length)
    (← IO.getStdout).write (← requireSome out "invalid HKDF parameters")
  | "setup" :: p :: digits => setup openSSL (← number p) (← digits.mapM number)
  | ["setup-fail", n] => setup (← Test.failOnce (← number n) openSSL) 0x00 []
  | "position" :: p :: i :: digits => position (← number p) (← number i) (← digits.mapM number)
  | [algo, count] =>
    let hash ← match algo with
      | "sha512" => pure openSSL.sha512
      | "sha3" => pure openSSL.sha3_512
      | _ => throw <| IO.userError "unknown digest"
    for _ in [:(← number count)] do emit (← hash (← field))
  | ["hmac"] => emit (← openSSL.hmac (← field) (← field))
  | ["extract"] => emit (← openSSL.extract (← field) (← field))
  | "seeds" :: p :: block :: steps :: digits =>
    seeds (← number p) (← number block) (← number steps) (← digits.mapM number)
  | "disclosures" :: p :: i :: j :: digits =>
    disclosures (← number p) (← number i) (← number j) (← digits.mapM number)
  | "verify-disclosure" :: p :: i :: digits =>
    verifyDisclosure (← number p) (← number i) (← digits.mapM number)
  | ["root"] => emit (← V3.rootId openSSL (ofArray (← field)))
  | _ => throw <| IO.userError "unknown test operation"
