/-
Cylor v3 §§5 and 7. These readers check layout and position constraints.
They do not verify a disclosure, WOTS+ signature or authentication path.
-/
import Cylor.Keys

namespace Cylor.Wire

open Codec

structure XmssSignature where
  leaf : Nat
  randomizer : Bytes
  wots : Bytes
  auth : Bytes

def xmssSignature (p : Profile) : Codec XmssSignature :=
  let leaf := (uint .u32).require (· < 2 ^ height p.width)
  let body := (bytes 64).pair ((bytes (131 * 64)).pair (bytes (64 * height p.width)))
  (leaf.pair body).record
    (fun (q, r, w, a) => ⟨q, r, w, a⟩)
    (fun x => (x.leaf, x.randomizer, x.wots, x.auth))
    (fun _ => rfl) (fun _ => rfl)

theorem xmssSignature_size (p : Profile) : (xmssSignature p).size = p.sizes.xmss := by
  change 4 + (64 + (131 * 64 + 64 * height p.width)) = xmssSigLen (height p.width)
  unfold xmssSigLen
  omega

def digit (p : Profile) : Codec Nat where
  size := 4
  valid i := i < p.width
  test _ := inferInstance
  put := be 4
  read := p.readDigit
  read_iff := Profile.digit_iff
  length _ := be_length ..

structure Child where
  position : Nat
  disclosure : Bytes
  next : Descriptor
  sig : XmssSignature

def childRecord (p : Profile) : Codec Child :=
  let tail := (descriptor p).pair (xmssSignature p)
  let fields := (digit p).pair ((bytes 64).pair tail)
  let child := fields.record
    (fun (i, r, d, s) => Child.mk i r d s)
    (fun x => (x.position, x.disclosure, x.next, x.sig))
    (fun _ => rfl) (fun _ => rfl)
  child.require fun x => 1 < p.depth ∧ x.sig.leaf = x.position % 2 ^ height p.width

structure Message where
  position : Nat
  disclosure : Bytes
  sig : XmssSignature

def messageRecord (p : Profile) : Codec Message :=
  let fields := (digit p).pair ((bytes 64).pair (xmssSignature p))
  let msg := fields.record
    (fun (i, r, s) => Message.mk i r s) (fun x => (x.position, x.disclosure, x.sig))
    (fun _ => rfl) (fun _ => rfl)
  msg.require fun x => x.sig.leaf = x.position % 2 ^ height p.width

theorem child_size (p : Profile) :
    (childRecord p).size = 68 + p.sizes.descriptor + p.sizes.xmss := by
  change 4 + (64 + ((descriptor p).size + (xmssSignature p).size)) = _
  rw [descriptor_size, xmssSignature_size]
  omega

theorem message_size (p : Profile) : (messageRecord p).size = 68 + p.sizes.xmss := by
  change 4 + (64 + (xmssSignature p).size) = _
  rw [xmssSignature_size]
  omega

theorem child_position {p : Profile} {x} (ok : (childRecord p).valid x) :
    x.position < p.width ∧ (descriptor p).valid x.next ∧
    x.sig.leaf = x.position % 2 ^ height p.width ∧ x.sig.leaf < 2 ^ height p.width :=
  ⟨ok.1.1, ok.1.2.2.1, ok.2.2, ok.1.2.2.2.1.2⟩

theorem message_position {p : Profile} {x} (ok : (messageRecord p).valid x) :
    x.position < p.width ∧ x.sig.leaf = x.position % 2 ^ height p.width ∧
    x.sig.leaf < 2 ^ height p.width :=
  ⟨ok.1.1, ok.2, ok.1.2.2.1.2⟩

structure Signature where
  children : List Child
  message : Message

/-- The leading byte must equal the trusted profile. It cannot select
the number, types or lengths of the records that follow. -/
def signature (p : Profile) : Codec Signature :=
  let children := (childRecord p).many (p.depth - 1)
  tagged [p.toByte] <|
    (children.pair (messageRecord p)).record
      (fun (cs, m) => ⟨cs, m⟩) (fun x => (x.children, x.message))
      (fun _ => rfl) (fun _ => rfl)

theorem signature_size (p : Profile) : (signature p).size = p.sizes.signature := by
  change 1 + ((p.depth - 1) * (childRecord p).size + (messageRecord p).size) =
    1 + p.depth * (68 + p.sizes.xmss) + (p.depth - 1) * p.sizes.descriptor
  rw [child_size, message_size]
  simp only [Profile.depth, Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_add]
  omega

/-- Unauthenticated until the chain and every signature have been checked. -/
def Signature.address (s : Signature) := s.children.map Child.position ++ [s.message.position]

theorem signature_path {p : Profile} {s} (h : (signature p).valid s) :
    s.address.length = p.depth ∧ ∀ i ∈ s.address, i < p.width := by
  have count : s.children.length = p.depth - 1 := h.1.1
  constructor
  · simp [Signature.address, count, Profile.depth]
  · intro i mem
    simp only [Signature.address, List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨x, hx, rfl⟩ | rfl
    · exact (child_position (p := p) (h.1.2 x hx)).1
    · exact (message_position (p := p) h.2).1

end Cylor.Wire
