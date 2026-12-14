/-
Test-only signing inputs for test_signer.py. Synthetic public material
distinguishes paths, chain indices and key blocks. The toy verifier echoes
its input. No private keys or cryptographic operations are involved.
-/
import Cylor.Reduction
import Cylor.TraceAuthentication
import Cylor.Sanity

open Cylor Cylor.Allocator Cylor.Signing Cylor.Wire

private def fill (n value : Nat) : Bytes :=
  List.replicate n ⟨value % 256, Nat.mod_lt _ (by decide)⟩

private def slot (P : List Nat) := P.foldl (fun x i => 17*x + i + 1) 0

private def material : Material where
  instanceId := ⟨fill 64 77, by simp [fill]⟩
  z := fun P j => ⟨be 4 j ++ fill 60 (slot P), by simp [be_length, fill]⟩
  key := fun P j => ⟨be 4 4 ++ fill 128 (3 * slot P + j), by simp [be_length, fill]⟩
  rootHash := fun bytes =>
    ⟨fill 64 (bytes.foldl (fun x b => (31*x + b.val) % 256) 0), by simp [fill]⟩

private def request (i : Nat) : Request := ⟨[0, 128, 255], be 4 i ++ [0, 255]⟩

private def complete (n i : Nat) : List Event :=
  [⟨n, .reserve (request i)⟩, ⟨n, .invoke [99]⟩, ⟨n, .finish⟩]

private def interrupted : List Event :=
  -- Root position 0 signed, but its child was never installed.
  [⟨0, .reserve (request 0)⟩, ⟨0, .invoke [98]⟩, ⟨0, .interrupt⟩, ⟨1, .recover⟩,
   ⟨0, .finish⟩] ++ complete 1 0 ++
  -- Lose (1,0) before invocation and (1,1) after invocation. A stale
  -- owner and a cached resend must add no entries.
  [⟨1, .reserve (request 0)⟩, ⟨1, .interrupt⟩, ⟨2, .recover⟩,
   ⟨2, .reserve (request 1)⟩, ⟨1, .invoke [97]⟩, ⟨2, .invoke [96]⟩,
   ⟨2, .interrupt⟩, ⟨3, .recover⟩, ⟨3, .resend⟩]

private def rollover : List Event :=
  interrupted ++ ((List.range 2046).flatMap fun k => complete 3 (k+2)) ++
  -- Roll into child 2 and sign the same request twice, ending just
  -- after the second invocation.
  complete 3 0 ++ [⟨3, .resend⟩] ++ complete 3 0 ++
  [⟨3, .reserve (request 0)⟩, ⟨3, .invoke [95]⟩]

private def ensure (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw <| IO.userError reason

private def hexDigit (d : Nat) := Char.ofNat (if d < 10 then 48+d else 87+d)

private def hex (xs : Bytes) : String :=
  String.mk (xs.flatMap fun b => [hexDigit (b.val/16), hexDigit (b.val%16)])

private def emit (code : Byte) (events : List Event) : IO Trace := do
  let p := Profile.ofByte code
  let some t := Signing.check events | throw <| IO.userError "request check"
  IO.println s!"PK {code.val} {hex (publicKey p material)}"
  let entries := log p material t
  let mut state := initial
  let mut rest := entries
  for event in t.events do
    if let .invoke _ := event.command then
      if let some args := pending p material state event.epoch then
        ensure (rest.head? == some args) "pre-call arguments disagree with log"
        rest := rest.drop 1
    state := (step (profile p.high p.low) state event).1
  ensure rest.isEmpty "unexplained log entries"
  for e in entries do
    let (_, block, leaf) := e.physical p
    let a := String.intercalate "." (e.call.address.map toString)
    IO.println s!"{a} {block} {leaf} {hex e.input}"
  return t

private def checkInterrupted : IO Unit := do
  let p := Profile.ofByte 0x12
  let some t := Signing.check interrupted | throw <| IO.userError "interrupted trace"
  let h := honest p material t
  let some lost := h.signed [1] 1 | throw <| IO.userError "lost invocation"
  let qs := Reduction.queries p material t
  ensure ((qs [] 0).length == 2 && (qs [0] 0).isEmpty) "unused child"
  ensure (qs [1] 0 == [[], lost] && !(lost.isEmpty)) "empty filler then lost invocation"
  ensure ((qs [1] 1).isEmpty) "premature padding"

private def checkRollover (t : Trace) : IO Unit := do
  let p := Profile.ofByte 0x12
  let h := honest p material t
  ensure ((h.signed [] 0).isSome && (h.signed [0] 0).isNone) "uninstalled child"
  ensure ((h.signed [1] 0).isNone && (h.signed [1] 1).isSome) "interrupted calls"
  ensure ((h.signed [2] 1).isSome && (h.signed [2] 2).isNone) "unfinished invocation"
  let some parent := h.signed [] 2 | throw <| IO.userError "missing rollover certificate"
  let some bottom := h.signed [2] 0 | throw <| IO.userError "missing rollover message"
  let qs := Reduction.queries p material t
  ensure ((qs [1] 0).length == 1024 && (qs [1] 0)[1023]? == h.signed [1] 1023)
    "end of first block"
  ensure ((qs [1] 1).length == 1024 && (qs [1] 1)[0]? == h.signed [1] 1024)
    "second block starts at zero"
  ensure ((qs [] 0)[2]? == some parent && (qs [2] 0)[0]? == some bottom &&
    (qs [2] 0).length == 2) "new slot and unfinished invocation"
  let S := verifier p toy
  let c : ChildRec S := ⟨2, disclosure material [] 2, h.desc [2], parent⟩
  let msg : MsgRec S := ⟨0, disclosure material [2] 0, bottom⟩
  let req := request 0
  let accepts := verifyFrom S h.R (h.desc []) [] [c] msg
  ensure (accepts req.context req.message) "rollover verification"
  ensure (!(accepts [] req.message) && !(accepts req.context (request 1).message))
    "accepted changed request"
  ensure (!(verifyFrom S h.R (h.desc []) [] [{ c with dchild := h.desc [1] }] msg
    req.context req.message)) "accepted sibling descriptor"

def main : IO Unit := do
  checkInterrupted
  let t ← emit 0x12 rollover
  checkRollover t
  -- One-layer partial key at exhaustion, then a nested certificate.
  let _ ← emit 0x00 ((List.range 513).flatMap (complete 0))
  let _ ← emit 0x22 (complete 0 0 ++ complete 0 0 ++ complete 0 0)
