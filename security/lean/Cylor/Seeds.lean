/- Cylor v3 §§3–4. Only the two digest functions are parameters. -/
import Cylor.Crypto
import Cylor.SigningInputs

namespace Cylor.Crypto

open Wire

/-- Adapt total functions on the model's Bytes. No foreign calls enter Id. -/
def ofPure (sha512 sha3 : Bytes → Signing.Fixed 64) : Hashes Id :=
  let lift := fun (f : Bytes → Signing.Fixed 64) (input : ByteArray) =>
    let d := f (ofArray input)
    (⟨toArray d.val, by simp [toArray, ByteArray.size, d.property]⟩ : Digest64)
  ⟨lift sha512, lift sha3⟩

namespace V3

def cfg (p : Profile) : Bytes := be 4 3 ++ [p.toByte]

/-- A slot path leaves room for at least one position digit. -/
abbrev Slot (p : Profile) :=
  { path : List Nat // path.length < p.depth ∧ ∀ i ∈ path, i < p.width }

def slot? (p : Profile) (path : List Nat) : Option (Slot p) :=
  if h : path.length < p.depth ∧ ∀ i ∈ path, i < p.width then some ⟨path, h⟩ else none

def rootSlot (p : Profile) : Slot p := ⟨[], by simp [Profile.depth]⟩

structure BlockSeeds where
  skSeed : Digest64
  skPrf : Digest64
  pubSeed : Digest64

variable {m : Type → Type} [Monad m] (hashes : Hashes m)

def extract (master : Digest64) : m Digest64 :=
  hashes.extract (toArray marker) master.val

def seedInfo {p : Profile} (label : Bytes) (slot : Slot p) (extra : Bytes) : ByteArray :=
  toArray (kdfInfo label (cfg p) slot.val extra)

/-- For the same profile, the actual HKDF info bytes distinguish block
coordinates and labels. This makes no claim about HKDF output collisions. -/
theorem blockInfo_inj {p : Profile} {l l' : Bytes} {s s' : Slot p}
    {t t' : Fin (keys p.width)} (hl : Fits l) (hl' : Fits l')
    (h : seedInfo l s (be 4 t.val) = seedInfo l' s' (be 4 t'.val)) :
    l = l' ∧ s = s' ∧ t = t' := by
  have len (a : Slot p) : a.val.length ≤ 16 :=
    Nat.le_trans (Nat.le_of_lt a.property.1) p.high.isLt
  have digit (a : Slot p) (i) (hi : i ∈ a.val) :=
    Nat.lt_of_lt_of_le (a.property.2 i hi) p.width_le
  have bound (b : Fin (keys p.width)) : b.val < 256 ^ 4 :=
    Nat.lt_of_lt_of_le b.isLt (Nat.le_trans (packing_ok p.low.val p.low.isLt).2.2.2.2 (by decide))
  have hcfg : Fits (cfg p) := by simp [Fits, cfg, be_length]
  have eq := congrArg ofArray h
  simp only [seedInfo, array_roundtrip] at eq
  obtain ⟨label, path, block⟩ := kdfInfo_inj hl hl' hcfg (be4_fits _) (be4_fits _)
    (len s) (len s') (digit s) (digit s') eq
  exact ⟨label, Subtype.ext path, Fin.ext (be_inj 4 _ _ (bound t) (bound t') block)⟩

private def derive {p : Profile} (prk : Digest64) (label : String) (slot : Slot p)
    (extra : Bytes) : m Digest64 :=
  hashes.expand64 prk (seedInfo (ofArray label.toUTF8) slot extra)

def instanceId (p : Profile) (prk : Digest64) : m Digest64 :=
  derive hashes prk "instance" (rootSlot p) []

def tail {p : Profile} (prk : Digest64) (slot : Slot p) : m Digest64 :=
  derive hashes prk "tail" slot []

def blockSeeds {p : Profile} (prk : Digest64) (slot : Slot p)
    (block : Fin (keys p.width)) : m BlockSeeds := do
  let extra := be 4 block.val
  return ⟨← derive hashes prk "xmss-sk" slot extra,
          ← derive hashes prk "xmss-prf" slot extra,
          ← derive hashes prk "xmss-pub" slot extra⟩

def link {p : Profile} (instanceId : Digest64) (slot : Slot p) (x : Digest64) : m Digest64 :=
  hashes.sha3_512 (toArray (F (ofArray "link".toUTF8)
    [cfg p, ofArray instanceId.val, pathEnc slot.val, ofArray x.val]))

/-- Hash the original public key bytes. The caller validates the key. -/
def rootId (publicKey : Bytes) : m Digest64 :=
  hashes.sha3_512 (toArray (F Signing.rootLabel [publicKey]))

theorem root_eq (p : Profile) (mat : Signing.Material) (sha512 : Bytes → Signing.Fixed 64) :
    ofArray (rootId (ofPure sha512 mat.rootHash) (Signing.publicKey p mat)).val =
      Signing.root p mat := by
  simp [rootId, ofPure, array_roundtrip, Signing.root]

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k) {p : Profile}
include same

theorem extract_related (master : Digest64) :
    R.rel (extract h master) (extract k master) :=
  Hashes.extract_related R same _ _

private theorem derive_related (prk : Digest64) (label : String) (slot : Slot p) (extra : Bytes) :
    R.rel (derive h prk label slot extra) (derive k prk label slot extra) :=
  Hashes.expand64_related R same _ _

theorem instanceId_related (p : Profile) (prk : Digest64) :
    R.rel (instanceId h p prk) (instanceId k p prk) :=
  derive_related R same _ _ _ _

theorem tail_related (prk : Digest64) (slot : Slot p) :
    R.rel (tail h prk slot) (tail k prk slot) :=
  derive_related R same _ _ _ _

theorem blockSeeds_related (prk : Digest64) (slot : Slot p) (block : Fin (keys p.width)) :
    R.rel (blockSeeds h prk slot block) (blockSeeds k prk slot block) :=
  R.bind (derive_related R same _ _ _ _) fun _ =>
    R.bind (derive_related R same _ _ _ _) fun _ =>
      R.bind (derive_related R same _ _ _ _) fun _ => R.pure _

end Related

end V3
end Cylor.Crypto
