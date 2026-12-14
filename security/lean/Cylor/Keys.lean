/-
Cylor v3 §§3–4. The profile comes from the pinned key. It selects the
number of blocks and the literal RFC 8391 identifier of every block.
-/
import Cylor.Codec

namespace Cylor.Wire

open Codec

def Profile.oid (p : Profile) : Nat :=
  match height p.width with
  | 10 => 4
  | 16 => 5
  | _ => 6

theorem Profile.oid_height (p : Profile) :
    (height p.width, p.oid) ∈ [(10, 4), (16, 5), (20, 6)] := by
  unfold oid height
  split
  · decide
  · split <;> decide

structure XmssKey where
  root : Bytes
  publicSeed : Bytes

def xmssKey (p : Profile) : Codec XmssKey :=
  tagged (be 4 p.oid) <|
    ((bytes 64).pair (bytes 64)).record
      (fun (r, s) => ⟨r, s⟩) (fun x => (x.root, x.publicSeed))
      (fun _ => rfl) (fun _ => rfl)

theorem xmssKey_size (p : Profile) : (xmssKey p).size = 132 := by
  change (be 4 p.oid).length + 128 = 132
  rw [be_length]

structure Descriptor where
  endpoint : Bytes
  blocks : List XmssKey

def descriptor (p : Profile) : Codec Descriptor :=
  ((bytes 64).pair ((xmssKey p).many (keys p.width))).record
    (fun (z, ks) => ⟨z, ks⟩) (fun x => (x.endpoint, x.blocks))
    (fun _ => rfl) (fun _ => rfl)

theorem descriptor_size (p : Profile) :
    (descriptor p).size = p.sizes.descriptor := by
  change 64 + keys p.width * (xmssKey p).size = 64 + 132 * keys p.width
  rw [xmssKey_size, Nat.mul_comm]

/-- The selected block exists even when the final tree is only partly used. -/
theorem block_in_range {p : Profile} {d : Descriptor} {i : Nat}
    (hd : (descriptor p).valid d) (hi : i < p.width) :
    i / 2 ^ height p.width < d.blocks.length := by
  have count : d.blocks.length = keys p.width := hd.2.1
  rw [count]
  exact key_in_range p.low.isLt hi

structure KeyBody where
  instanceId : Bytes
  root : Descriptor

def publicKey (p : Profile) : Codec KeyBody :=
  tagged (be 4 3 ++ [p.toByte]) <|
    ((bytes 64).pair (descriptor p)).record
      (fun (n, d) => ⟨n, d⟩) (fun x => (x.instanceId, x.root))
      (fun _ => rfl) (fun _ => rfl)

theorem publicKey_size (p : Profile) :
    (publicKey p).size = p.sizes.publicKey := by
  change 5 + (64 + (descriptor p).size) = 5 + 64 + p.sizes.descriptor
  rw [descriptor_size, Nat.add_assoc]

structure TrustedKey where
  profile : Profile
  body : KeyBody

def TrustedKey.encode (key : TrustedKey) : Option Bytes :=
  (publicKey key.profile).encode key.body

/-- Only the application's pinned bytes may supply the profile. The
profile-specific decoder also checks the entire five-byte header. -/
def TrustedKey.decode (input : Bytes) : Option TrustedKey := do
  let code ← input[4]?
  let p := Profile.ofByte code
  let body ← (publicKey p).decode input
  return ⟨p, body⟩

theorem TrustedKey.decode_iff {input key} :
    decode input = some key ↔ key.encode = some input := by
  rcases key with ⟨p, body⟩
  simp only [decode, encode, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def,
    Codec.decode_iff, Option.some.injEq, TrustedKey.mk.injEq]
  constructor
  · rintro ⟨_, _, _, enc, rfl, rfl⟩
    exact enc
  · intro enc
    have code : input[4]? = some p.toByte := by
      rw [(encode_iff.mp enc).2]
      simp only [publicKey, tagged]
      rw [List.getElem?_append_left (by simp [be_length])]
      rfl
    exact ⟨_, code, _, by rwa [Profile.decode_byte], Profile.decode_byte _, rfl⟩

theorem TrustedKey.roundtrip {key : TrustedKey} (ok : (publicKey key.profile).valid key.body) :
    key.encode.bind decode = some key := by
  rw [encode, Codec.encode, if_pos ok, Option.some_bind, decode_iff, encode]
  exact encode_iff.mpr ⟨ok, rfl⟩

theorem TrustedKey.accepted {input key} (h : decode input = some key) :
    (publicKey key.profile).valid key.body ∧ input.length = key.profile.sizes.publicKey := by
  obtain ⟨valid, rfl⟩ := encode_iff.mp (decode_iff.mp h)
  exact ⟨valid, ((publicKey key.profile).length valid).trans (publicKey_size _)⟩

end Cylor.Wire
