/-
Spec §5: what a verifier accepts, and what an honest signer signs.
XMSS is a black box here. Nothing in this file assumes it is secure.
-/
import Cylor.Encoding
namespace Cylor

/-- The pieces of XMSS and of the wire format that verification uses. -/
structure Scheme where
  /-- XMSS public keys and signatures. -/
  XPk : Type
  XSig : Type
  /-- Positions per slot. -/
  b : Nat
  /-- Leaves per XMSS key. -/
  s : Nat
  /-- RFC 8391 verification of `(message, signature)` with the leaf number fixed by the caller. -/
  xverify : XPk → Nat → Bytes → XSig → Bool
  /-- XMSS key number `t` read from a slot descriptor. -/
  keyOf : Bytes → Nat → Option XPk
  /-- Step 4, the disclosure chain: descriptor, slot address, position, disclosure. -/
  chainOk : Bytes → List Nat → Nat → Bytes → Bool

/-- ASCII `child`. -/
def lblChild : Bytes := [99, 104, 105, 108, 100]
/-- ASCII `message`. -/
def lblMessage : Bytes := [109, 101, 115, 115, 97, 103, 101]

/-- Spec: `path(P)` concatenates the `U32` digits of `P`. -/
def pathEnc : List Nat → Bytes
  | [] => []
  | i :: P => be 4 i ++ pathEnc P

/-- Spec: `child_input = F("child", R, path(P), U32(i), r, Dchild)`. -/
def childInput (R : Bytes) (P : List Nat) (i : Nat) (r D : Bytes) : Bytes :=
  F lblChild [R, pathEnc P, be 4 i, r, D]

/-- Spec: `message_input = F("message", R, path(P), U32(i), r, context, M)`. -/
def msgInput (R : Bytes) (P : List Nat) (i : Nat) (r ctx M : Bytes) : Bytes :=
  F lblMessage [R, pathEnc P, be 4 i, r, ctx, M]

/-- Spec: `child_record = U32(i) || r || Dchild || XMSS_signature(child_input)`. -/
structure ChildRec (S : Scheme) where
  i : Nat
  r : Bytes
  dchild : Bytes
  sig : S.XSig

/-- Spec: `message_record = U32(i) || r || XMSS_signature(message_input)`. -/
structure MsgRec (S : Scheme) where
  i : Nat
  r : Bytes
  sig : S.XSig

instance (x : Bytes) : Decidable (Fits x) := inferInstanceAs (Decidable (x.length < 256 ^ 8))

/-- Steps 2 to 4 at one level: digit in range, XMSS signature under key `i / s` at leaf
`i % s`, disclosure chain. -/
def levelOk (S : Scheme) (D : Bytes) (P : List Nat) (i : Nat) (r input : Bytes)
    (σ : S.XSig) : Bool :=
  decide (i < S.b) &&
  (match S.keyOf D (i / S.s) with
   | some pk => S.xverify pk (i % S.s) input σ
   | none => false) &&
  S.chainOk D P i r

/-- Spec §5 Verify from slot `P` with descriptor `D`: the child records, then the message
record. -/
def verifyFrom (S : Scheme) (R : Bytes) :
    Bytes → List Nat → List (ChildRec S) → MsgRec S → Bytes → Bytes → Bool
  | D, P, [], m, ctx, M =>
      decide (Fits m.r) && decide (Fits ctx) && decide (Fits M) &&
      levelOk S D P m.i m.r (msgInput R P m.i m.r ctx M) m.sig
  | D, P, c :: cs, m, ctx, M =>
      decide (Fits c.r) && decide (Fits c.dchild) &&
      levelOk S D P c.i c.r (childInput R P c.i c.r c.dchild) c.sig &&
      verifyFrom S R c.dchild (P ++ [c.i]) cs m ctx M

/-- Everything an honest signer has put under one root.

`signed P i` is the one byte string XMSS-signed at position `i` of slot `P`, if any. It is
a function, so a position signs at most one input: that is the one-time rule of spec §6.
`discipline` is the only other rule: a position signs either the certificate of its own
child slot, or a message record. -/
structure Honest where
  /-- Root identifier. -/
  R : Bytes
  /-- The signer's descriptor for each slot. -/
  desc : List Nat → Bytes
  signed : List Nat → Nat → Option Bytes
  desc_fits : ∀ P, Fits (desc P)
  discipline : ∀ P i m, signed P i = some m →
    i < 256 ^ 4 ∧
    ((∃ r, Fits r ∧ m = childInput R P i r (desc (P ++ [i]))) ∨
     (∃ r ctx M, Fits r ∧ Fits ctx ∧ Fits M ∧ m = msgInput R P i r ctx M))

/-- Slots the signer has certified, starting from the root. -/
inductive Opened (H : Honest) : List Nat → Prop
  | root : Opened H []
  | child {P : List Nat} {i : Nat} {r : Bytes} : Opened H P →
      H.signed P i = some (childInput H.R P i r (H.desc (P ++ [i]))) → Opened H (P ++ [i])

/-- The signer signed `(ctx, M)` at position `i` of bottom slot `P`. -/
def Issued (H : Honest) (P : List Nat) (i : Nat) (ctx M : Bytes) : Prop :=
  ∃ r, H.signed P i = some (msgInput H.R P i r ctx M)

/-- A forgery against one XMSS key of the signer: a signature that verifies under a key of
an opened slot, on a byte string that slot never signed at any position. -/
def XmssForgery (S : Scheme) (H : Honest) : Prop :=
  ∃ (P : List Nat) (i : Nat) (pk : S.XPk) (msg : Bytes) (σ : S.XSig),
    Opened H P ∧ i < S.b ∧ S.keyOf (H.desc P) (i / S.s) = some pk ∧
    S.xverify pk (i % S.s) msg σ = true ∧ ∀ j, H.signed P j ≠ some msg

end Cylor
