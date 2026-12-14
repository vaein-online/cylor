/- Single-tree XMSS-SHA2_{10,16,20}_512 for one Cylor v3 block. -/
import Cylor.Merkle
import Cylor.DigestBytes
import Cylor.Records
import Cylor.Seeds

namespace Cylor.Crypto.Xmss

open Wire

private theorem capacity (p : Profile) : 2 ^ height p.width ≤ 2^20 := by
  unfold height
  split
  · exact Nat.le_refl _
  · split <;> decide

/-- Retain the slot and block number used for seed derivation with the
cached tree. The caller must keep all blocks bound to the correct root. -/
structure Block (p : Profile) where
  private mk ::
  slot : V3.Slot p
  number : Fin (keys p.width)
  private seeds : V3.BlockSeeds
  private tree : Tree (height p.width)

variable {m : Type → Type} [Monad m] (hashes : Hashes m) {p : Profile}

/-- Generate the entire physical tree, even for a 512-position slot. -/
def generateUsing (jobs : Schedule m)
    (fetch : Fin (keys p.width) → m (Tree (height p.width)) → m (Tree (height p.width)))
    (prk : Digest64) (slot : V3.Slot p) (number : Fin (keys p.width)) :
    m (Block p) := do
  let seeds ← V3.blockSeeds hashes prk slot number
  let tree ← fetch number <| buildUsing hashes seeds.pubSeed jobs seeds.skSeed (height p.width) 0
    (by simpa only [Nat.zero_add, Nat.one_mul] using capacity p)
  return ⟨slot, number, seeds, tree⟩

def generate := generateUsing (p := p) hashes serial (fun _ => id)

def Block.publicKey (block : Block p) : XmssKey :=
  ⟨ofArray block.tree.root.val, ofArray block.seeds.pubSeed.val⟩

/-- Same block seeds and full physical capacity as the signing cache.
Return only public material and discard subtrees as they are hashed. -/
def deriveKeyUsing (jobs : Schedule m) (prk : Digest64) (slot : V3.Slot p) (number : Fin (keys p.width)) :
    m XmssKey := do
  let seeds ← V3.blockSeeds hashes prk slot number
  let root ← buildRootUsing hashes seeds.pubSeed jobs seeds.skSeed (height p.width) 0
    (by simpa only [Nat.zero_add, Nat.one_mul] using capacity p)
  return ⟨ofArray root.val, ofArray seeds.pubSeed.val⟩

def deriveKey := deriveKeyUsing (p := p) hashes serial

theorem deriveKey_eq (hashes : Hashes Id) (prk : Digest64) (slot : V3.Slot p)
    (number : Fin (keys p.width)) :
    deriveKey hashes prk slot number = (generate hashes prk slot number).publicKey := by
  simp only [deriveKey, deriveKeyUsing, generate, generateUsing, Block.publicKey,
    Id.bind_eq, Id.pure_eq, id_eq]
  exact congrArg (fun d : Digest64 => XmssKey.mk (ofArray d.val) _)
    (buildRoot_eq hashes _ _ _ _ _)

private def padPRF := toArray (be 64 3)
private def padMsg := toArray (be 64 2)

/-- Algorithm 12 uses different index widths for PRF and H_msg. -/
private def randomizer (skPrf : Digest64) (q : Wots.Leaf) : m Digest64 :=
  hashes.sha512 (padPRF ++ skPrf.val ++ toArray (be 32 q.val))

private def messageHash (r root : Digest64) (q : Wots.Leaf) (input : Bytes) : m Digest64 :=
  hashes.sha512 (padMsg ++ r.val ++ root.val ++ toArray (be 64 q.val) ++ toArray input)

private def signWots (sk pub : Digest64) (q : Wots.Leaf) (digest : Digest64) :
    m Wots.Elements :=
  let ds := Wots.digits digest
  Wots.elements fun j => do
    let x ← Wots.chainStart hashes sk pub q j
    Wots.chain hashes pub q j x 0 ds[j.val].val (by omega)

/-- Select exclusively from the current reservation. In particular, never
reduce an out-of-slot position modulo the number of physical leaves. -/
def Block.reservedLeaf? (block : Block p) (s : Allocator.State) (epoch : Nat) :
    Option (Fin (2 ^ height p.width)) := do
  guard (s.epoch == epoch)
  let .reserved plan _ := s.phase | none
  let i ← plan.address.getLast?
  guard (plan.address.dropLast == block.slot.val && i < p.width)
  let size := 2 ^ height p.width
  guard (i / size == block.number.val)
  return ⟨i % size, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem Block.reservation {block : Block p} {s : Allocator.State} {epoch q}
    (ok : block.reservedLeaf? s epoch = some q) :
    s.epoch = epoch ∧ ∃ plan req i,
      s.phase = .reserved plan req ∧ plan.address.getLast? = some i ∧
      plan.address.dropLast = block.slot.val ∧ i < p.width ∧
      i / 2 ^ height p.width = block.number.val ∧ q.val = i % 2 ^ height p.width := by
  cases h : s.phase <;> simp [reservedLeaf?, h, guard, Option.bind_eq_some] at ok
  rename_i plan req
  obtain ⟨epochEq, i, hi, ⟨path, within⟩, number, rfl⟩ := ok
  exact ⟨epochEq, plan, req, i, rfl, hi, path, within, number, rfl⟩

/-- Trusted primitive entry. The authority must have durably consumed this
reservation and must invoke once with its exact framed input. A snapshot
of the allocator cannot enforce freshness or exclusive access by itself. -/
def signReserved (block : Block p) (s : Allocator.State) (epoch : Nat) (input : Bytes) :
    m (Option Bytes) := do
  let some leaf := block.reservedLeaf? s epoch | return none
  let q : Wots.Leaf := ⟨leaf.val, Nat.lt_of_lt_of_le leaf.isLt (capacity p)⟩
  let r ← randomizer hashes block.seeds.skPrf q
  let digest ← messageHash hashes r block.tree.root q input
  let ots ← signWots hashes block.seeds.skSeed block.seeds.pubSeed q digest
  let auth := (block.tree.path q).reverse.flatMap fun x => ofArray x.val
  return (xmssSignature p).encode ⟨q.val, ofArray r.val, ofArray (Wots.toBytes ots), auth⟩

private theorem bytes_size (x : ByteArray) : (ofArray x).length = x.size := by
  cases x
  simp [ofArray, ByteArray.size]

private theorem auth_size (xs : List Digest64) :
    (xs.flatMap fun x => ofArray x.val).length = 64 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, bytes_size, x.property, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

/-- The trusted profile supplies the identifier and both 64-byte fields
of a generated block key fit the exact 132-byte codec. -/
theorem Block.publicKey_valid (block : Block p) : (xmssKey p).valid block.publicKey := by
  change (ofArray block.tree.root.val).length = 64 ∧ (ofArray block.seeds.pubSeed.val).length = 64
  simp only [bytes_size, block.tree.root.property, block.seeds.pubSeed.property, and_self]

/-- A deterministic provider and a matching reservation always produce
the canonical length and reserved leaf, at every supported height. -/
theorem sign_shape (hashes : Hashes Id) (block : Block p) (s : Allocator.State)
    (epoch : Nat) (input : Bytes) {q} (ok : block.reservedLeaf? s epoch = some q) :
    ∃ bytes sig, signReserved hashes block s epoch input = some bytes ∧
      bytes.length = p.sizes.xmss ∧ (xmssSignature p).decode bytes = some sig ∧ sig.leaf = q.val := by
  have encode (r : Digest64) (ots : Wots.Elements) (path : List Digest64)
      (len : path.length = height p.width) :
      let sig := XmssSignature.mk q.val (ofArray r.val) (ofArray (Wots.toBytes ots))
        (path.flatMap fun x => ofArray x.val)
      ∃ bytes decoded, (xmssSignature p).encode sig = some bytes ∧
        bytes.length = p.sizes.xmss ∧ (xmssSignature p).decode bytes = some decoded ∧
        decoded.leaf = q.val := by
    intro sig
    have valid : (xmssSignature p).valid sig := by
      have bound := Nat.lt_of_lt_of_le q.isLt (capacity p)
      refine ⟨⟨?_, q.isLt⟩, ?_, ?_, ?_⟩
      · change q.val < 256^4
        omega
      · exact (bytes_size _).trans r.property
      · exact (bytes_size _).trans (Wots.toBytes_size ots)
      · exact (auth_size path).trans (congrArg (64 * ·) len)
    have enc : (xmssSignature p).encode sig = some ((xmssSignature p).put sig) :=
      Codec.encode_iff.mpr ⟨valid, rfl⟩
    exact ⟨_, sig, enc, ((xmssSignature p).length valid).trans (xmssSignature_size p),
      Codec.decode_iff.mpr enc, rfl⟩
  simp only [signReserved, ok, Id.bind_eq, Id.pure_eq]
  apply encode
  rw [List.length_reverse, Tree.path_length]

private def recover (pub : Digest64) (q : Wots.Leaf) (digest : Digest64)
    (ots : Wots.Elements) (path : List Digest64) : m Digest64 := do
  let pk ← Wots.reconstruct hashes pub q digest ots
  climb hashes pub q (← ltree hashes pub q pk) path

/-- Algorithms 13–14. The caller selects the key and expected physical
leaf from the logical position. Decode using only the pinned profile.
Malformed inputs return false. Hash provider errors propagate through m. -/
def verify (p : Profile) (publicKey : Bytes) (expected : Nat) (input signature : Bytes) :
    m Bool := do
  if h : expected < 2 ^ height p.width ∧ expected < p.width then
    let some pk := (xmssKey p).decode publicKey | return false
    let some sig := (xmssSignature p).decode signature | return false
    if sig.leaf != expected then return false
    let some root := digest? (toArray pk.root) | return false
    let some pub := digest? (toArray pk.publicSeed) | return false
    let some r := digest? (toArray sig.randomizer) | return false
    let some ots := Wots.fromBytes? (toArray sig.wots) | return false
    let auth := toArray sig.auth
    let some siblings := digests fun k : Fin (height p.width) =>
      digest? (auth.extract (64*k.val) (64*(k.val+1))) | return false
    let q : Wots.Leaf := ⟨expected, Nat.lt_of_lt_of_le h.1 (capacity p)⟩
    let digest ← messageHash hashes r root q input
    let result ← recover hashes pub q digest ots siblings.toArray.toList.reverse
    return decide (result.val.data = root.val.data)
  else return false

theorem verify_index (hashes : Hashes Id) {key expected input signature}
    (ok : verify hashes p key expected input signature = true) :
    expected < 2 ^ height p.width ∧ expected < p.width ∧
    ∃ pk sig, (xmssKey p).decode key = some pk ∧
      (xmssSignature p).decode signature = some sig ∧ sig.leaf = expected := by
  unfold verify at ok
  split at ok <;> try contradiction
  rename_i bounds
  split at ok <;> try contradiction
  rename_i pk keyEq
  split at ok <;> try contradiction
  rename_i sig sigEq
  by_cases eq : sig.leaf = expected
  · exact ⟨bounds.1, bounds.2, pk, sig, keyEq, sigEq, eq⟩
  · simp [eq] at ok

/-- Before serialization, completing the actual signing chains and
following the generated path recovers the generated root for every digest. -/
theorem recover_honest (hashes : Hashes Id) (sk pub digest : Digest64) (q : Wots.Leaf)
    (n : Nat) (bound : (0+1) * 2^n ≤ 2^20) (inside : q.val < 2^n) :
    let tree : Tree n := build hashes pub sk n 0 bound
    recover hashes pub q digest (signWots hashes sk pub q digest) (tree.path q) = tree.root := by
  have ots : Wots.reconstruct hashes pub q digest (signWots hashes sk pub q digest) =
      Wots.publicKey hashes sk pub q := by
    apply Wots.reconstruct_honest
    intro j
    simp only [signWots, Wots.elements, digests_get, Id.bind_eq]
  simp only [recover, Id.bind_eq, ots]
  exact climb_path hashes pub sk q n 0 bound (Nat.div_eq_of_lt inside)

private theorem verify_bytes (hashes : Hashes Id) (p : Profile)
    (root pub r : Digest64) (q : Wots.Leaf) (input bytes : Bytes)
    (ots : Wots.Elements) (path : List Digest64)
    (inside : q.val < 2 ^ height p.width ∧ q.val < p.width)
    (len : path.length = height p.width)
    (encoded : (xmssSignature p).encode ⟨q.val, ofArray r.val, ofArray (Wots.toBytes ots),
      path.reverse.flatMap fun x => ofArray x.val⟩ = some bytes)
    (key : (xmssKey p).valid ⟨ofArray root.val, ofArray pub.val⟩)
    (recovered : recover hashes pub q (messageHash hashes r root q input) ots path = root) :
    verify hashes p ((xmssKey p).put ⟨ofArray root.val, ofArray pub.val⟩)
      q.val input bytes = true := by
  have pk := Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨key, rfl⟩)
  obtain ⟨siblings, read, order⟩ := digests_roundtrip path.reverse
    ((List.length_reverse path).trans len)
  simp only [verify, dif_pos inside, pk, Codec.decode_iff.mpr encoded, bne_self_eq_false,
    Bool.false_eq_true, if_false, digest_roundtrip, bytes_roundtrip (Wots.toBytes ots),
    Wots.fromBytes_toBytes, read, Id.bind_eq, Id.pure_eq, order, List.reverse_reverse,
    recovered, decide_true]

/-- The actual bytes signed for a matching reservation verify under the
generated block's encoded public key on the identical input and physical
leaf. The logical width check also covers a half-used height-10 tree. -/
theorem verify_honest (hashes : Hashes Id) (prk : Digest64) (slot : V3.Slot p)
    (number : Fin (keys p.width)) (s : Allocator.State) (epoch : Nat) (input : Bytes)
    {q} (ok : (generate hashes prk slot number).reservedLeaf? s epoch = some q) :
    let block := generate hashes prk slot number
    ∃ bytes, signReserved hashes block s epoch input = some bytes ∧
      verify hashes p ((xmssKey p).put block.publicKey) q.val input bytes = true := by
  obtain ⟨_, _, _, i, _, _, _, within, _, leaf⟩ := Block.reservation ok
  have width : q.val < p.width := leaf ▸ Nat.lt_of_le_of_lt (Nat.mod_le i _) within
  obtain ⟨bytes, _, signed, _⟩ := sign_shape hashes _ s epoch input ok
  refine ⟨bytes, signed, ?_⟩
  simp only [signReserved, ok, Id.bind_eq, Id.pure_eq] at signed
  let j : Wots.Leaf := ⟨q.val, Nat.lt_of_lt_of_le q.isLt (capacity p)⟩
  refine verify_bytes hashes p _ _ _ j input bytes _ _ ⟨q.isLt, width⟩
    (Tree.path_length _ _) signed (Block.publicKey_valid _) ?_
  simp only [generate, generateUsing, id_eq, Id.bind_eq, Id.pure_eq]
  exact recover_honest hashes _ _ _ j _ _ q.isLt

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k)
include same

theorem generateUsing_related {jobs : Schedule m} (law : jobs.Sound R)
    (prk : Digest64) (slot : V3.Slot p) (number : Fin (keys p.width)) :
    R.rel (generateUsing h jobs (fun _ => id) prk slot number) (generate k prk slot number) :=
  R.bind (V3.blockSeeds_related R same prk slot number) fun seeds =>
    R.bind (buildUsing_related seeds.pubSeed R same law seeds.skSeed _ _ _) fun _ => R.pure _

theorem deriveKeyUsing_related {jobs : Schedule m} (law : jobs.Sound R)
    (prk : Digest64) (slot : V3.Slot p) (number : Fin (keys p.width)) :
    R.rel (deriveKeyUsing h jobs prk slot number) (deriveKey k prk slot number) :=
  R.bind (V3.blockSeeds_related R same prk slot number) fun seeds =>
    R.bind (buildRootUsing_related seeds.pubSeed R same law seeds.skSeed _ _ _) fun _ => R.pure _

theorem generate_related (prk : Digest64) (slot : V3.Slot p) (number : Fin (keys p.width)) :
    R.rel (generate h prk slot number) (generate k prk slot number) :=
  R.bind (V3.blockSeeds_related R same prk slot number) fun seeds =>
    R.bind (build_related seeds.pubSeed R same seeds.skSeed _ _ _) fun _ => R.pure _

theorem deriveKey_related (prk : Digest64) (slot : V3.Slot p) (number : Fin (keys p.width)) :
    R.rel (deriveKey h prk slot number) (deriveKey k prk slot number) :=
  R.bind (V3.blockSeeds_related R same prk slot number) fun seeds =>
    R.bind (buildRoot_related seeds.pubSeed R same seeds.skSeed _ _ _) fun _ => R.pure _

private theorem randomizer_related (skPrf : Digest64) (q : Wots.Leaf) :
    R.rel (randomizer h skPrf q) (randomizer k skPrf q) :=
  same.sha512 _

private theorem messageHash_related (r root : Digest64) (q : Wots.Leaf) (input : Bytes) :
    R.rel (messageHash h r root q input) (messageHash k r root q input) :=
  same.sha512 _

private theorem signWots_related (sk pub : Digest64) (q : Wots.Leaf) (digest : Digest64) :
    R.rel (signWots h sk pub q digest) (signWots k sk pub q digest) :=
  digests_related R fun j =>
    R.bind (Wots.chainStart_related pub q j R same sk) fun _ =>
      Wots.chain_related pub q j R same _ _ _ _

/-- A mismatched reservation hashes nothing. On a match the same relation
holds through the randomizer, message hash, every WOTS+ chain and encoding. -/
theorem signReserved_related (block : Block p) (s : Allocator.State) (epoch : Nat)
    (input : Bytes) :
    R.rel (signReserved h block s epoch input) (signReserved k block s epoch input) := by
  unfold signReserved
  split
  · exact R.bind (randomizer_related R same _ _) fun _ =>
      R.bind (messageHash_related R same _ _ _ _) fun _ =>
        R.bind (signWots_related R same _ _ _ _) fun _ => R.pure _
  · exact R.pure _

private theorem recover_related (pub : Digest64) (q : Wots.Leaf) (digest : Digest64)
    (ots : Wots.Elements) (path : List Digest64) :
    R.rel (recover h pub q digest ots path) (recover k pub q digest ots path) :=
  R.bind (Wots.reconstruct_related pub q R same digest ots) fun _ =>
    R.bind (ltree_related pub R same q _) fun _ => climb_related pub R same q _ path

/-- The XMSS verifier under two related providers: the message hash, the
WOTS+ chains, the L-tree and the Merkle path. -/
theorem verify_related (p : Profile) (publicKey : Bytes) (expected : Nat)
    (input signature : Bytes) :
    R.rel (verify h p publicKey expected input signature)
      (verify k p publicKey expected input signature) := by
  unfold verify
  repeat' first
    | exact R.pure _
    | split
    | refine R.bind (R.pure _) fun _ => ?_
    | dsimp only
  all_goals
    exact R.bind (messageHash_related R same _ _ _ _) fun _ =>
      R.bind (recover_related R same _ _ _ _ _) fun _ => R.pure _

end Related

end Cylor.Crypto.Xmss
