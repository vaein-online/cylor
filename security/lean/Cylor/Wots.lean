/- RFC 8391 §3, WOTSP-SHA2_512. Each v3 block is a single XMSS tree. -/
import Init.Data.Vector.Lemmas
import Cylor.Crypto
import Cylor.Wire

namespace Cylor.Crypto.Wots

/-- The largest v3 tree has height 20. XMSS also checks the block's actual height. -/
abbrev Leaf := Fin (2 ^ 20)
abbrev Index := Fin 131
abbrev Digit := Fin 16

/-- Algorithm 1 reads the high nibble first. -/
def messageDigits (digest : Digest64) : Vector Digit 128 :=
  Vector.ofFn fun i =>
    let b := digest.val[i.val / 2]'(by rw [digest.property]; omega)
    if i.val % 2 = 0 then
      ⟨b.toNat / 16, by have : b.toNat < 256 := b.toNat_lt_size; omega⟩
    else
      ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩

def checksum (ds : List Digit) : Nat :=
  (ds.map fun d => 15 - d.val).sum

theorem checksum_bound (ds : List Digit) : checksum ds ≤ 15 * ds.length := by
  induction ds with
  | nil => simp [checksum]
  | cons d ds ih =>
    simp only [checksum, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- Algorithm 5. Reading three nibbles of the left-aligned two-byte
checksum is equivalent to writing the sum as three big-endian digits. -/
def digits (digest : Digest64) : Vector Digit 131 :=
  let ds := messageDigits digest
  let c := checksum ds.toArray.toList
  let nibble := fun n => (⟨n % 16, Nat.mod_lt _ (by decide)⟩ : Digit)
  ((ds.push (nibble (c / 256))).push (nibble (c / 16))).push (nibble c)

theorem digest_byte (digest : Digest64) (i : Fin 64) :
    16 * (digits digest)[2 * i.val].val + (digits digest)[2 * i.val + 1].val =
      (digest.val[i.val]'(by rw [digest.property]; exact i.isLt)).toNat := by
  simp (disch := omega) only [digits, Vector.getElem_push_lt, messageDigits, Vector.getElem_ofFn]
  simp [Nat.mul_add_mod, Nat.mul_add_div, Nat.div_add_mod]

theorem checksum_exact (digest : Digest64) :
    let ds := digits digest
    256 * ds[128].val + 16 * ds[129].val + ds[130].val =
      checksum (messageDigits digest).toArray.toList := by
  have bound := checksum_bound (messageDigits digest).toArray.toList
  rw [Array.length_toList, Vector.size_toArray] at bound
  simp only [digits, Vector.getElem_push_last, Vector.getElem_push_lt (by decide : 128 < 129),
    Vector.getElem_push_lt (by decide : 128 < 130), Vector.getElem_push_lt (by decide : 129 < 130)]
  omega

/-- Layer, tree (two words) and address type are zero. The remaining
four U32 words identify the OTS key, chain, hash step and key or mask. -/
def address (q : Leaf) (j : Index) (k : Fin 15) (selector : Fin 2) : ByteArray :=
  Wire.toArray (be 16 0 ++ be 4 q.val ++ be 4 j.val ++ be 4 k.val ++ be 4 selector.val)

private def padF := Wire.toArray (be 64 0)
private def padPRF := Wire.toArray (be 64 3)
private def padKeyGen := Wire.toArray (be 64 4)

variable {m : Type → Type} [Monad m] (hashes : Hashes m)

/-- Cylor §4 uses the reference expansion with domain 4 and PUB_SEED. -/
def chainStart (skSeed pubSeed : Digest64) (q : Leaf) (j : Index) : m Digest64 :=
  hashes.sha512 (padKeyGen ++ skSeed.val ++ pubSeed.val ++ address q j 0 0)

variable (pubSeed : Digest64) (q : Leaf) (j : Index)

private def step (k : Fin 15) (x : Digest64) : m Digest64 := do
  let prf := padPRF ++ pubSeed.val
  let key ← hashes.sha512 (prf ++ address q j k 0)
  let mask ← hashes.sha512 (prf ++ address q j k 1)
  hashes.sha512 (padF ++ key.val ++ masked x mask)

/-- Algorithm 2. The bound rules out the error branch, including on a
suffix starting at a nonzero digit. Only steps 0 through 14 are hashed. -/
def chain (x : Digest64) (start : Nat) : (steps : Nat) → start + steps ≤ 15 → m Digest64
  | 0, _ => pure x
  | n+1, h => do
    let prev ← chain x start n (by omega)
    step hashes pubSeed q j ⟨start + n, h⟩ prev

theorem chain_add (hashes : Hashes Id) (x : Digest64) (start a b : Nat)
    (h : start + (a + b) ≤ 15) :
    chain hashes pubSeed q j (chain hashes pubSeed q j x start a (by omega))
      (start + a) b (by omega) = chain hashes pubSeed q j x start (a + b) h := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [Nat.add_succ, chain, Id.bind_eq, ih (by omega), Nat.add_assoc]
    rfl

/-- Signatures and uncompressed public keys have the same shape. -/
abbrev Elements := Vector Digest64 131

/-- Compute one element per chain in address order, propagating failures. -/
abbrev elements (f : Index → m Digest64) : m Elements := digests f

def toBytes (xs : Elements) : ByteArray :=
  xs.toArray.foldl (fun out x => out ++ x.val) (ByteArray.mkEmpty (131 * 64))

theorem toBytes_size (xs : Elements) : (toBytes xs).size = 131 * 64 := by
  have append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
    cases a
    cases b
    change (ByteArray.append _ _).size = _
    simp [ByteArray.append, ByteArray.copySlice, ByteArray.size]
    omega
  have fold (ds : List Digest64) (acc : ByteArray) :
      (ds.foldl (fun out x => out ++ x.val) acc).size = acc.size + ds.length * 64 := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih =>
      rw [List.foldl_cons, ih, append, d.property, List.length_cons, Nat.succ_mul]
      omega
  rw [toBytes, ← Array.foldl_toList, fold, Array.length_toList, Vector.size_toArray]
  rfl

def fromBytes? (bytes : ByteArray) : Option Elements := do
  guard (bytes.size == 131 * 64)
  elements fun j => digest? (bytes.extract (64 * j.val) (64 * (j.val + 1)))

/-- Algorithm 4 computes all endpoints without requiring a signing position. -/
def publicKey (skSeed pubSeed : Digest64) (q : Leaf) : m Elements :=
  elements fun j => do
    let x ← chainStart hashes skSeed pubSeed q j
    chain hashes pubSeed q j x 0 15 (by decide)

/-- Algorithm 6 finishes the chains. XMSS authenticates the resulting
public key separately using the L-tree and Merkle authentication path. -/
def reconstruct (digest : Digest64) (sig : Elements) : m Elements :=
  let ds := digits digest
  elements fun j =>
    let d := ds[j.val]
    chain hashes pubSeed q j sig[j.val] d.val (15 - d.val) (by omega)

/-- For every deterministic digest function, completing an honest signature
gives exactly the key generated from the two seeds. Algorithm 5 is expressed
here as the per-chain condition, without exporting a sign-at-leaf API. -/
theorem reconstruct_honest (hashes : Hashes Id) (skSeed digest : Digest64) (sig : Elements)
    (honest : ∀ j : Index, sig[j.val] =
      chain hashes pubSeed q j (chainStart hashes skSeed pubSeed q j) 0
        (digits digest)[j.val].val (by omega)) :
    reconstruct hashes pubSeed q digest sig = publicKey hashes skSeed pubSeed q := by
  refine Vector.ext ?_
  intro i hi
  simp only [reconstruct, publicKey, elements, digests_get, Id.bind_eq, honest ⟨i, hi⟩]
  let d := (digits digest)[i]
  have sum : d.val + (15 - d.val) = 15 := by omega
  have joined := chain_add pubSeed q ⟨i, hi⟩ hashes (chainStart hashes skSeed pubSeed q ⟨i, hi⟩)
    0 d.val (15 - d.val) (by omega)
  simp only [Nat.zero_add, sum] at joined
  exact joined

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k)
include same

theorem chainStart_related (skSeed : Digest64) :
    R.rel (chainStart h skSeed pubSeed q j) (chainStart k skSeed pubSeed q j) :=
  same.sha512 _

private theorem step_related (s : Fin 15) (x : Digest64) :
    R.rel (step h pubSeed q j s x) (step k pubSeed q j s x) :=
  R.bind (same.sha512 _) fun _ => R.bind (same.sha512 _) fun _ => same.sha512 _

theorem chain_related (x : Digest64) (start : Nat) :
    ∀ (steps : Nat) (bound : start + steps ≤ 15),
      R.rel (chain h pubSeed q j x start steps bound) (chain k pubSeed q j x start steps bound)
  | 0, _ => R.pure x
  | steps + 1, _ =>
    R.bind (chain_related x start steps (by omega)) fun _ => step_related pubSeed q j R same _ _

theorem publicKey_related (skSeed : Digest64) :
    R.rel (publicKey h skSeed pubSeed q) (publicKey k skSeed pubSeed q) :=
  digests_related R fun j =>
    R.bind (chainStart_related pubSeed q j R same skSeed) fun x =>
      chain_related pubSeed q j R same x _ _ _

theorem reconstruct_related (digest : Digest64) (sig : Elements) :
    R.rel (reconstruct h pubSeed q digest sig) (reconstruct k pubSeed q digest sig) :=
  digests_related R fun _ => chain_related pubSeed q _ R same _ _ _ _

end Related

end Cylor.Crypto.Wots
