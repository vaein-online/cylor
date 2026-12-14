/- Cylor v3 §§3–4. Deterministic material for one profile and seed.
No counters, signing calls or child certificates are created here. -/
import Cylor.Disclosure
import Cylor.Xmss

namespace Cylor.Crypto.V3

open Wire

variable {p : Profile}

/-- Extend a checked slot only when another layer remains. -/
def childSlot? (parent : Slot p) (i : Nat) : Option (Slot p) :=
  slot? p (parent.val ++ [i])

theorem childSlot_iff {parent child : Slot p} {i : Nat} :
    childSlot? parent i = some child ↔ child.val = parent.val ++ [i] := by
  unfold childSlot? slot?
  split
  · simp [Subtype.ext_iff, eq_comm]
  · rename_i bad
    exact iff_of_false (by simp) (fun h => bad (h ▸ child.property))

/-- A descriptor's key and physical XMSS coordinates for a logical position. -/
structure Selection (p : Profile) where
  block : Fin (keys p.width)
  leaf : Fin (2 ^ height p.width)
  key : XmssKey

def select? (p : Profile) (d : Descriptor) (i : Nat) : Option (Selection p) :=
  if h : i < p.width ∧ (descriptor p).valid d then
    let s := 2 ^ height p.width
    some ⟨⟨i / s, key_in_range p.low.isLt h.1⟩,
      ⟨i % s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
      d.blocks[i / s]'(block_in_range h.2 h.1)⟩
  else none

theorem select_iff (p : Profile) (d : Descriptor) (i : Nat) :
    (select? p d i).isSome ↔ i < p.width ∧ (descriptor p).valid d := by
  unfold select?
  split <;> simp_all

/-- Secret derivation state. Keep the PRK and the instance identifier
together, even when rebuilding just one descendant. -/
structure Instance (p : Profile) where
  private mk ::
  prk : Digest64
  id : Digest64

structure Root where
  bytes : Bytes
  identifier : Digest64

namespace Instance

variable {m : Type → Type} [Monad m] (hashes : Hashes m)

def derive (p : Profile) (master : Digest64) : m (Instance p) := do
  let prk ← extract hashes master
  return ⟨prk, ← instanceId hashes p prk⟩

/-- Generate only this slot. Each block contributes its public key in
block-number order. No tree or chain is retained. -/
def setupUsing (jobs : Xmss.Schedule m) (inst : Instance p) (slot : Slot p) : m Descriptor := do
  let z ← endpoint hashes inst.id slot inst.prk
  let blocks ← (List.finRange (keys p.width)).mapM (Xmss.deriveKeyUsing hashes jobs inst.prk slot)
  return ⟨ofArray z.val, blocks⟩

def setup := setupUsing (p := p) hashes Xmss.serial

def disclose (inst : Instance p) (slot : Slot p) (i : Fin p.width) : m Digest64 :=
  disclosure hashes inst.id slot inst.prk i

/-- Hash the exact canonical bytes returned to the caller. -/
def rootFrom (inst : Instance p) (descriptor : m Descriptor) : m (Option Root) := do
  let d ← descriptor
  let key : TrustedKey := ⟨p, ofArray inst.id.val, d⟩
  let some bytes := key.encode | return none
  return some ⟨bytes, ← rootId hashes bytes⟩

def rootUsing (jobs : Xmss.Schedule m) (inst : Instance p) : m (Option Root) :=
  inst.rootFrom hashes (inst.setupUsing hashes jobs (rootSlot p))

def root := rootUsing (p := p) hashes Xmss.serial

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k)
include same

theorem derive_related (p : Profile) (master : Digest64) :
    R.rel (derive h p master) (derive k p master) :=
  R.bind (extract_related R same master) fun prk =>
    R.bind (instanceId_related R same p prk) fun _ => R.pure _

theorem setup_related (inst : Instance p) (slot : Slot p) :
    R.rel (inst.setup h slot) (inst.setup k slot) :=
  R.bind (endpoint_related R same inst.id slot inst.prk) fun _ =>
    R.bind (mapM_related R (Xmss.deriveKey_related R same inst.prk slot) _) fun _ => R.pure _

theorem disclose_related (inst : Instance p) (slot : Slot p) (i : Fin p.width) :
    R.rel (inst.disclose h slot i) (inst.disclose k slot i) :=
  disclosure_related R same inst.id slot inst.prk i

theorem rootUsing_related {jobs : Xmss.Schedule m} (law : jobs.Sound R) (inst : Instance p) :
    R.rel (inst.rootUsing h jobs) (inst.root k) := by
  have setupEq (slot : Slot p) : R.rel (inst.setupUsing h jobs slot) (inst.setup k slot) :=
    R.bind (endpoint_related R same inst.id slot inst.prk) fun _ =>
      R.bind (mapM_related R (Xmss.deriveKeyUsing_related R same law inst.prk slot) _)
        fun _ => R.pure _
  unfold root rootUsing rootFrom
  refine R.bind (setupEq _) fun d => ?_
  dsimp only
  split
  · exact R.bind (same.sha3_512 _) fun _ => R.pure _
  · exact R.pure _

theorem root_related (inst : Instance p) :
    R.rel (inst.root h) (inst.root k) :=
  rootUsing_related R same (Xmss.serial_sound R) inst

end Related

section Deterministic

variable (hashes : Hashes Id) (inst : Instance p) (slot : Slot p)

private theorem digest_length (x : Digest64) : (ofArray x.val).length = 64 := by
  apply Eq.trans _ x.property
  simp [ofArray, ByteArray.size]

theorem setup_valid : (descriptor p).valid (inst.setup hashes slot) := by
  refine ⟨digest_length _, ?_, ?_⟩
  · simp only [setup, setupUsing, Id.bind_eq, Id.pure_eq, List.mapM_id, List.length_map, List.length_finRange]
  · intro key mem
    simp only [setup, setupUsing, Id.bind_eq, Id.pure_eq, List.mapM_id, List.mem_map] at mem
    obtain ⟨t, _, rfl⟩ := mem
    change (xmssKey p).valid (Xmss.deriveKey hashes inst.prk slot t)
    rw [Xmss.deriveKey_eq]
    exact Xmss.Block.publicKey_valid _

/-- Every usable digit selects the same block key as the full signing
cache at this slot. The leaf is the remainder within that block. -/
theorem setup_select (i : Fin p.width) :
    let t : Fin (keys p.width) := ⟨i.val / 2 ^ height p.width, key_in_range p.low.isLt i.isLt⟩
    let q : Fin (2 ^ height p.width) :=
      ⟨i.val % 2 ^ height p.width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    select? p (inst.setup hashes slot) i.val =
      some ⟨t, q, (Xmss.generate hashes inst.prk slot t).publicKey⟩ := by
  rw [select?, dif_pos ⟨i.isLt, inst.setup_valid hashes slot⟩]
  simp only [setup, setupUsing, Id.bind_eq, Id.pure_eq, List.mapM_id, List.getElem_map,
    List.getElem_finRange]
  rw [← Xmss.deriveKey_eq]
  rfl

theorem setup_disclosure (i : Fin p.width) :
    ofArray (Disclosure.forward (link hashes inst.id slot) (i.val + 1)
      (inst.disclose hashes slot i)).val = (inst.setup hashes slot).endpoint := by
  rw [disclose, disclosure_endpoint]
  rfl

theorem root_correct :
    ∃ bytes, inst.root hashes = some ⟨bytes, rootId hashes bytes⟩ ∧
      TrustedKey.decode bytes =
        some ⟨p, ofArray inst.id.val, inst.setup hashes (rootSlot p)⟩ := by
  let key : TrustedKey := ⟨p, ofArray inst.id.val, inst.setup hashes (rootSlot p)⟩
  have enc : key.encode = some ((publicKey p).put key.body) :=
    Codec.encode_iff.mpr ⟨⟨digest_length _, inst.setup_valid hashes _⟩, rfl⟩
  refine ⟨_, ?_, TrustedKey.decode_iff.mpr enc⟩
  unfold key setup at enc
  simp only [root, rootUsing, rootFrom, Id.bind_eq, Id.pure_eq]
  rw [enc]
  rfl

end Deterministic
end Instance
end Cylor.Crypto.V3
