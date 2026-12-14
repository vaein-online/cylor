/-
Cylor v3 §§4–5. The signing keys of one slot and the exact bytes of each
XMSS call, computed from the seed. For deterministic hashes these bytes
are the inputs of the signing log in the honest signer proof.
-/
import Cylor.Checkpoints
import Cylor.Setup
import Cylor.Signer

namespace Cylor.Crypto.V3

open Wire Disclosure

variable {p : Profile}

/-- One slot's private chain cache and every block with its cached tree. -/
structure SlotKeys (p : Profile) where
  slot : Slot p
  chain : Checkpoints Digest64 p
  blocks : List (Xmss.Block p)

def SlotKeys.descriptor (k : SlotKeys p) : Descriptor :=
  ⟨ofArray k.chain.endpoint.val, k.blocks.map (·.publicKey)⟩

/-- What one reserved call signs, and the bytes of its record that come
before the XMSS signature. -/
structure Framed where
  input : Bytes
  header : Bytes

/-- Split a reserved address into its slot and its position there. Both
are checked against the profile. -/
def locate? (p : Profile) (address : List Nat) : Option (Slot p × Fin p.width) := do
  let i ← address.getLast?
  let slot ← slot? p address.dropLast
  if h : i < p.width then some (slot, ⟨i, h⟩) else none

namespace Instance

variable {m : Type → Type} [Monad m] (hashes : Hashes m)

/-- Compute the public endpoint while saving the stride-32 points. -/
def checkpoints (inst : Instance p) (slot : Slot p) : m (Checkpoints Digest64 p) := do
  Checkpoints.build p (link hashes inst.id slot) (← tail hashes inst.prk slot)

theorem checkpoints_related {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m}
    {k : Hashes n} (same : R.Providers h k) (inst : Instance p) (slot : Slot p) :
    R.rel (inst.checkpoints h slot) (inst.checkpoints k slot) :=
  R.bind (tail_related R same inst.prk slot) fun _ =>
    Checkpoints.build_related R (fun _ => same.sha3_512 _) _ _

/-- Build every block of the slot in full. The descriptor and all of the
slot's authentication paths come from these trees. -/
def slotKeysUsing (jobs : Xmss.Schedule m)
    (fetch : Fin (keys p.width) → m (Xmss.Tree (height p.width)) → m (Xmss.Tree (height p.width)))
    (inst : Instance p) (slot : Slot p) : m (SlotKeys p) := do
  let z ← inst.checkpoints hashes slot
  let blocks ← (List.finRange (keys p.width)).mapM (Xmss.generateUsing hashes jobs fetch inst.prk slot)
  return ⟨slot, z, blocks⟩

def slotKeys := slotKeysUsing (p := p) hashes Xmss.serial (fun _ => _root_.id)

/-- Equality covers the entire slot including every authentication path. -/
theorem slotKeysUsing_related {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m}
    {k : Hashes n} (same : R.Providers h k) {jobs : Xmss.Schedule m} (law : jobs.Sound R)
    (inst : Instance p) (slot : Slot p) :
    R.rel (inst.slotKeysUsing h jobs (fun _ => _root_.id) slot) (inst.slotKeys k slot) :=
  R.bind (checkpoints_related R same inst slot) fun _ =>
    R.bind (mapM_related R (Xmss.generateUsing_related R same law inst.prk slot) _)
      fun _ => R.pure _

theorem slotKeys_related {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m}
    {k : Hashes n} (same : R.Providers h k) (inst : Instance p) (slot : Slot p) :
    R.rel (inst.slotKeys h slot) (inst.slotKeys k slot) :=
  R.bind (checkpoints_related R same inst slot) fun _ =>
    R.bind (mapM_related R (Xmss.generate_related R same inst.prk slot) _) fun _ => R.pure _

/-- With no cache, use the original tail walk as the specification. The
host supplies the chain of the slot it has just located and certified. -/
def reveal (inst : Instance p) (slot : Slot p) (i : Fin p.width) :
    Option (Checkpoints Digest64 p) → m Digest64
  | none => inst.disclose hashes slot i
  | some c => c.read (link hashes inst.id slot) i

/-- `child_input` and the start of `child_record`. The disclosure comes
from the parent's chain. -/
def frameChild (inst : Instance p) (R : Digest64) (slot : Slot p) (i : Fin p.width)
    (next : Descriptor) (cache : Option (Checkpoints Digest64 p) := none) :
    m (Option Framed) := do
  let some d := (descriptor p).encode next | return none
  let r := ofArray (← inst.reveal hashes slot i cache).val
  return some ⟨childInput (ofArray R.val) slot.val i.val r d, be 4 i.val ++ r ++ d⟩

/-- `message_input` and the start of `message_record`. -/
def frameMessage (inst : Instance p) (R : Digest64) (slot : Slot p) (i : Fin p.width)
    (request : Allocator.Request) (cache : Option (Checkpoints Digest64 p) := none) :
    m Framed := do
  let r := ofArray (← inst.reveal hashes slot i cache).val
  return ⟨msgInput (ofArray R.val) slot.val i.val r request.context request.message,
    be 4 i.val ++ r⟩

/-- Frame one reserved call. A call without a document certifies the slot
at its own address, whose keys the caller supplies. -/
def frame (inst : Instance p) (keysOf : Slot p → m (SlotKeys p)) (R : Digest64)
    (q : Allocator.Call) (cache : Option (Checkpoints Digest64 p) := none) :
    m (Option Framed) := do
  let some (slot, i) := locate? p q.address | return none
  match q.document with
  | some request => return some (← inst.frameMessage hashes R slot i request cache)
  | none =>
    let some child := slot? p q.address | return none
    inst.frameChild hashes R slot i (← keysOf child).descriptor cache

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k) (inst : Instance p)
include same

theorem reveal_related (slot : Slot p) (i : Fin p.width) (cache : Option (Checkpoints Digest64 p)) :
    R.rel (inst.reveal h slot i cache) (inst.reveal k slot i cache) := by
  cases cache with
  | none => exact disclose_related R same inst slot i
  | some _ => exact Checkpoints.read_related R (fun _ => same.sha3_512 _) _ _

theorem frameChild_related (root : Digest64) (slot : Slot p) (i : Fin p.width)
    (next : Descriptor) (cache : Option (Checkpoints Digest64 p) := none) :
    R.rel (inst.frameChild h root slot i next cache) (inst.frameChild k root slot i next cache) := by
  unfold frameChild
  split
  · exact R.bind (reveal_related R same inst slot i cache) fun _ => R.pure _
  · exact R.pure _

theorem frameMessage_related (root : Digest64) (slot : Slot p) (i : Fin p.width)
    (request : Allocator.Request) (cache : Option (Checkpoints Digest64 p) := none) :
    R.rel (inst.frameMessage h root slot i request cache) (inst.frameMessage k root slot i request cache) :=
  R.bind (reveal_related R same inst slot i cache) fun _ => R.pure _

/-- Only a child certificate needs a key lookup. The relation covers both
the exact XMSS input and the record header that precedes the signature. -/
theorem frame_related {keys : Slot p → m (SlotKeys p)} {keys' : Slot p → n (SlotKeys p)}
    (lookup : ∀ slot, R.rel (keys slot) (keys' slot)) (root : Digest64) (q : Allocator.Call)
    (cache : Option (Checkpoints Digest64 p) := none) :
    R.rel (inst.frame h keys root q cache) (inst.frame k keys' root q cache) := by
  unfold frame
  split
  · split
    · exact R.bind (frameMessage_related R same inst _ _ _ _ cache) fun _ => R.pure _
    · split
      · exact R.bind (lookup _) fun _ => frameChild_related R same inst _ _ _ _ cache
      · exact R.pure _
  · exact R.pure _

end Related

section Deterministic

variable (hashes : Hashes Id) (inst : Instance p)

private theorem digest_length (x : Digest64) : (ofArray x.val).length = 64 := by
  apply Eq.trans _ x.property
  simp [ofArray, ByteArray.size]

private def zeros (n : Nat) : Signing.Fixed n := ⟨List.replicate n 0, List.length_replicate ..⟩

private theorem key_length (slot : Slot p) (t : Fin (keys p.width)) :
    ((xmssKey p).put (Xmss.deriveKey hashes inst.prk slot t)).length = 132 := by
  rw [Xmss.deriveKey_eq, (xmssKey p).length (Xmss.Block.publicKey_valid _), xmssKey_size]

/-- The chain value `z[j]` of the slot at `P`. -/
def chain (P : List Nat) (j : Nat) : Signing.Fixed 64 :=
  match slot? p P with
  | some slot =>
    ⟨ofArray (forward (link hashes inst.id slot) (p.width - j) (tail hashes inst.prk slot)).val,
      digest_length _⟩
  | none => zeros 64

/-- The encoded public key of block `j` in the slot at `P`. -/
def blockKey (P : List Nat) (j : Nat) : Signing.Fixed 132 :=
  match slot? p P with
  | some slot =>
    if h : j < keys p.width then
      ⟨(xmssKey p).put (Xmss.deriveKey hashes inst.prk slot ⟨j, h⟩), key_length hashes inst slot _⟩
    else zeros 132
  | none => zeros 132

/-- The material of the honest signer proof for this seed. Outside the
profile's slots the values are never used. -/
def material : Signing.Material where
  instanceId := ⟨ofArray inst.id.val, digest_length _⟩
  z := chain hashes inst
  key := blockKey hashes inst
  rootHash := fun bytes => ⟨ofArray (hashes.sha3_512 (toArray bytes)).val, digest_length _⟩

private theorem slot_mk {P : List Nat} (h : P.length < p.depth ∧ ∀ i ∈ P, i < p.width) :
    slot? p P = some ⟨P, h⟩ := dif_pos h

private theorem slot_val (slot : Slot p) : slot? p slot.val = some slot :=
  slot_mk slot.property

private theorem flatMap_range {n : Nat} (g : Nat → Bytes) (f : Fin n → Bytes)
    (same : ∀ j (h : j < n), g j = f ⟨j, h⟩) :
    (List.range n).flatMap g = (List.finRange n).flatMap f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.finRange_succ_last, List.flatMap_append, List.flatMap_append,
      List.flatMap_map, ih (fun i => f i.castSucc) (fun j h => same j (by omega))]
    simp [same n (by omega), Fin.last]

theorem checkpoints_endpoint (slot : Slot p) :
    (inst.checkpoints hashes slot).endpoint = endpoint hashes inst.id slot inst.prk :=
  Checkpoints.build_endpoint _ _ p

theorem reveal_cached (slot : Slot p) (i : Fin p.width) :
    inst.reveal hashes slot i (some (inst.slotKeys hashes slot).chain) =
      inst.disclose hashes slot i :=
  Checkpoints.read_build _ _ i

/-- Equality of both the XMSS input and the entire header, for child
certificates as well as messages. No hypothesis about the child lookup. -/
theorem frame_cached (keysOf : Slot p → Id (SlotKeys p)) (R : Digest64) (q : Allocator.Call)
    {slot : Slot p} {i : Fin p.width} (located : locate? p q.address = some (slot, i)) :
    inst.frame hashes keysOf R q (some (inst.slotKeys hashes slot).chain) =
      inst.frame hashes keysOf R q := by
  simp only [frame, located]
  split
  · simp only [frameMessage, reveal_cached] <;> rfl
  · split
    · simp only [frameChild, reveal_cached] <;> rfl
    · rfl

theorem slotKeys_descriptor (slot : Slot p) :
    (inst.slotKeys hashes slot).descriptor = inst.setup hashes slot := by
  simp only [slotKeys, slotKeysUsing, setup, setupUsing, SlotKeys.descriptor, Id.bind_eq, Id.pure_eq, List.mapM_id,
    List.map_map, checkpoints_endpoint]
  congr 1
  exact List.map_congr_left fun t _ => (Xmss.deriveKey_eq hashes inst.prk slot t).symm

/-- The model's descriptor of a slot is the encoded setup result. -/
theorem material_desc (slot : Slot p) :
    Signing.desc p (inst.material hashes) slot.val =
      (descriptor p).put (inst.setup hashes slot) := by
  change ((inst.material hashes).z slot.val 0).val ++
      (List.range (keys p.width)).flatMap (fun j => ((inst.material hashes).key slot.val j).val) =
    (inst.setup hashes slot).endpoint ++ (inst.setup hashes slot).blocks.flatMap (xmssKey p).put
  congr 1
  · simp only [material, chain, slot_val]
    rfl
  · simp only [setup, setupUsing, Id.bind_eq, Id.pure_eq, List.mapM_id, List.flatMap_map]
    exact flatMap_range _ _ fun j h => by simp [material, blockKey, slot_val, h, Xmss.deriveKey]

theorem material_disclosure (slot : Slot p) (i : Fin p.width) :
    Signing.disclosure (inst.material hashes) slot.val i.val =
      ofArray (inst.disclose hashes slot i).val := by
  simp only [Signing.disclosure, material, chain, slot_val]
  rfl

/-- The model's public key and root identifier are the bytes and the
identifier that key generation returns. -/
theorem material_root {root : Root} (rooted : inst.root hashes = some root) :
    root.bytes = Signing.publicKey p (inst.material hashes) ∧
      ofArray root.identifier.val = Signing.root p (inst.material hashes) := by
  obtain ⟨bytes, eq, decoded⟩ := inst.root_correct hashes
  rw [eq, Option.some.injEq] at rooted
  subst rooted
  have enc := Codec.encode_iff.mp (TrustedKey.decode_iff.mp decoded)
  have key : bytes = Signing.publicKey p (inst.material hashes) := by
    rw [enc.2]
    change (be 4 3 ++ [p.toByte]) ++ (ofArray inst.id.val ++
      (descriptor p).put (inst.setup hashes (rootSlot p))) = _
    rw [← material_desc]
    simp [Signing.publicKey, material, rootSlot]
  refine ⟨key, ?_⟩
  rw [key]
  rfl

theorem frameMessage_payload {root : Root} (rooted : inst.root hashes = some root)
    (slot : Slot p) (i : Fin p.width) (request : Allocator.Request) :
    (inst.frameMessage hashes root.identifier slot i request).input =
      Signing.payload p (inst.material hashes) slot.val i.val (some request) := by
  simp only [frameMessage, Id.bind_eq, Id.pure_eq, Signing.payload,
    (material_root hashes inst rooted).2, reveal, material_disclosure]

theorem frameChild_payload {root : Root} (rooted : inst.root hashes = some root)
    {slot child : Slot p} (i : Fin p.width) (next : child.val = slot.val ++ [i.val]) :
    ∃ framed, inst.frameChild hashes root.identifier slot i (inst.setup hashes child) =
        some framed ∧
      framed.input = Signing.payload p (inst.material hashes) slot.val i.val none := by
  have enc : (descriptor p).encode (inst.setup hashes child) =
      some ((descriptor p).put (inst.setup hashes child)) :=
    Codec.encode_iff.mpr ⟨inst.setup_valid hashes child, rfl⟩
  refine ⟨_, by simp only [frameChild, enc, Id.bind_eq, Id.pure_eq]; rfl, ?_⟩
  simp only [Signing.payload, (material_root hashes inst rooted).2, reveal, material_disclosure,
    ← next, material_desc]

/-- Every call that the authority logs can be framed from the seed, and
the framed bytes are that call's input in the signing log. -/
theorem frame_log {root : Root} (rooted : inst.root hashes = some root) {t : Signing.Trace}
    {q : Allocator.Call} (mem : q ∈ Signing.calls p t) :
    ∃ framed, inst.frame hashes (inst.slotKeys hashes) root.identifier q = some framed ∧
      framed.input = (Signing.prepare p (inst.material hashes) q).input := by
  obtain ⟨P, i, eq⟩ := Signing.split_call mem
  rcases q with ⟨address, doc⟩
  change address = P ++ [i] at eq
  subst eq
  have pos := Signing.position mem
  have inside : P.length < p.depth ∧ ∀ j ∈ P, j < p.width := ⟨by have := pos.depth; omega, pos.path⟩
  have located : locate? p (P ++ [i]) = some (⟨P, inside⟩, ⟨i, pos.digit⟩) := by
    simp [locate?, slot_mk inside, pos.digit]
  simp only [frame, located, Signing.prepare, List.dropLast_concat, List.getLastD_concat]
  cases doc with
  | some request =>
    exact ⟨_, rfl, frameMessage_payload hashes inst rooted ⟨P, inside⟩ ⟨i, pos.digit⟩ request⟩
  | none =>
    have deeper : (P ++ [i]).length < p.depth ∧ ∀ j ∈ P ++ [i], j < p.width := by
      have bottom := pos.bottom
      have depth := pos.depth
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at bottom
      refine ⟨by simp; omega, fun j hj => ?_⟩
      rcases List.mem_append.mp hj with old | last
      · exact pos.path j old
      · rw [List.mem_singleton.mp last]
        exact pos.digit
    have child : slot? p (P ++ [i]) = some ⟨P ++ [i], deeper⟩ := slot_mk deeper
    obtain ⟨framed, ok, input⟩ := frameChild_payload hashes inst rooted
      (slot := ⟨P, inside⟩) (child := ⟨P ++ [i], deeper⟩) ⟨i, pos.digit⟩ rfl
    refine ⟨framed, ?_, input⟩
    simp only [child, Id.bind_eq, slotKeys_descriptor]
    exact ok

/-- Each call that the signer machine requests frames to its own entry
in the signing log of the machine's journal. -/
theorem machine_log {root : Root} (rooted : inst.root hashes = some root)
    (xs : List Signer.Input) {q : Allocator.Call}
    (mem : q ∈ Signer.called (Signer.run p Signer.start xs).outputs) :
    ∃ framed, inst.frame hashes (inst.slotKeys hashes) root.identifier q = some framed ∧
      (⟨q, framed.input⟩ : Signing.Entry) ∈
        Signing.log p (inst.material hashes) (Signer.trace p xs) := by
  rw [Signer.requested] at mem
  obtain ⟨framed, ok, input⟩ := frame_log hashes inst rooted mem
  exact ⟨framed, ok, List.mem_map.mpr ⟨q, mem, by rw [input]; rfl⟩⟩

end Deterministic
end Instance
end Cylor.Crypto.V3
