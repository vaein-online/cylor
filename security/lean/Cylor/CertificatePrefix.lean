/- Under one pinned signer, compare the actual certificate bytes on a
shared path. The log fixes the input at a position. XMSS verification
alone need not fix the signature on that input. -/
import Cylor.Compact

namespace Cylor.Crypto.V3.Compact

open Wire

variable (sha512 : Bytes → Signing.Fixed 64) (p : Profile) (mat : Signing.Material)
  (t : Signing.Trace)

local notation "hashes" => ofPure sha512 mat.rootHash
local notation "S" => scheme hashes p (instanceOf mat)

/-- A forgery in one of the records decoded from these detached bytes. -/
def Forged (ctx M sig : Bytes) : Prop :=
  ∃ s, (signature p).decode sig = some s ∧
    ForgedIn S (Signing.honest p mat t) []
      (s.children.map (childRec hashes p (instanceOf mat)))
      (msgRec hashes p (instanceOf mat) s.message) ctx M

/-- The bytes at one position, the exact entry into XMSS, and the check
under the block key and leaf selected by that position. -/
structure CheckedChild (P : List Nat) (i : Nat) (cert : Option Bytes) (pk σ : Bytes) :
    Prop where
  bytes : cert = some (be 4 i ++ (Signing.disclosure mat P i ++
    (Signing.desc p mat (P ++ [i]) ++ σ)))
  logged : ⟨⟨P ++ [i], none⟩, Signing.payload p mat P i none⟩ ∈ Signing.log p mat t
  key : (S).keyOf (Signing.desc p mat P) (i / Signing.leaves p) = some pk
  verified : Xmss.verify hashes p pk (i % Signing.leaves p)
    (Signing.payload p mat P i none) σ = true

/-- Two different XMSS signatures in the two rebuilt prefixes. Each
occupies the same position and verifies on that position's logged input. -/
def SecondSignature (a b : Accepted) (k : Nat) : Prop :=
  ∃ j < k, ∃ (i : Nat) (pk σ τ : Bytes),
    σ ≠ τ ∧ a.address.take j = b.address.take j ∧
    a.address[j]? = some i ∧ b.address[j]? = some i ∧
    CheckedChild sha512 p mat t (a.address.take j) i
      (certificates p a.signature)[j]? pk σ ∧
    CheckedChild sha512 p mat t (a.address.take j) i
      (certificates p b.signature)[j]? pk τ

/-- Follow the verifier and the signer's descriptors together to the
requested child. The instance parameter only affects disclosure checks. -/
private theorem checked_at {N : Digest64} {ctx M : Bytes}
    {m : MsgRec (scheme hashes p N)} (cs : List Child) (P : List Nat)
    (ok : verifyFrom (scheme hashes p N) (Signing.root p mat) (Signing.desc p mat P) P
      (cs.map (childRec hashes p N)) m ctx M = true)
    (signed : ∀ before c after, cs = before ++ c :: after →
      let Q := P ++ before.map Child.position
      ⟨Q ++ [c.position], none⟩ ∈ Signing.calls p t ∧
        c.disclosure = Signing.disclosure mat Q c.position ∧
        (descriptor p).put c.next = Signing.desc p mat (Q ++ [c.position]))
    (j : Nat) (inside : j < cs.length) :
    ∃ i pk σ, (cs.map Child.position)[j]? = some i ∧
      CheckedChild sha512 p mat t (P ++ (cs.map Child.position).take j) i
        (cs.map (childRecord p).put)[j]? pk σ := by
  induction cs generalizing P j with
  | nil => simp at inside
  | cons c cs ih =>
    have head := signed [] c cs rfl
    simp only [List.map_nil, List.append_nil] at head
    obtain ⟨call, disclosure, desc⟩ := head
    simp only [List.map_cons, childRec, verifyFrom, Bool.and_eq_true, desc] at ok
    cases j with
    | succ j =>
      have tail := ih (P ++ [c.position]) ok.2 (by
        intro before d after eq
        simpa [List.append_assoc] using signed (c :: before) d after (by rw [eq]; rfl))
        j (by simpa using inside)
      simpa [List.append_assoc] using tail
    | zero =>
      have check := ok.1.2
      simp only [levelOk, Bool.and_eq_true, disclosure] at check
      cases key : (scheme hashes p N).keyOf (Signing.desc p mat P)
          (c.position / (scheme hashes p N).s) with
      | none => simp [key] at check
      | some pk =>
        rw [key] at check
        simp only [List.map_cons, List.take_zero, List.append_nil, List.getElem?_cons_zero]
        refine ⟨c.position, pk, (xmssSignature p).put c.sig, rfl, ?_,
          Signing.entry_iff.mpr ⟨call, rfl⟩, key, check.1.2⟩
        change some (be 4 c.position ++ (c.disclosure ++
          ((descriptor p).put c.next ++ (xmssSignature p).put c.sig))) = _
        rw [disclosure, desc]

private theorem verified_child {ctx M : Bytes} {a : Accepted}
    (ok : verify hashes (Signing.publicKey p mat) ctx M a.signature = some a.address)
    (clean : ¬ Forged sha512 p mat t ctx M a.signature)
    {j : Nat} (inside : j < p.depth - 1) :
    ∃ i pk σ, a.address[j]? = some i ∧
      CheckedChild sha512 p mat t (a.address.take j) i
        (certificates p a.signature)[j]? pk σ := by
  obtain ⟨s, hs, address, provenance⟩ := verify_certified sha512 p mat t ok
  have signed := provenance.resolve_right fun forged => clean ⟨s, hs, forged⟩
  obtain ⟨key, s', N, hk, hs', _, typed, _⟩ := (verify_iff _).mp ok
  obtain ⟨profile, _, root⟩ := pinned_key hk
  rw [root, profile, root_eq] at typed
  rw [profile] at hs'
  cases Option.some.inj (hs.symm.trans hs')
  have bound : j < s.children.length := by
    rw [show s.children.length = p.depth - 1 from (Codec.accepted hs).1.1.1]
    exact inside
  rw [address, Signature.address, List.getElem?_append_left (by simpa using bound),
    List.take_append_of_le_length (by simpa using Nat.le_of_lt bound)]
  simp only [certificates, layout_signature hs]
  simpa only [List.nil_append] using
    checked_at sha512 p mat t s.children [] typed (by simpa using signed) j bound

/-- Under one pinned key, equal digits give identical certificate bytes
unless one signature contains a forgery or the two give distinct XMSS
signatures on one logged child input. -/
theorem verified_prefix {a b : Accepted} {ctx M ctx' M' : Bytes} {k : Nat}
    (left : verify hashes (Signing.publicKey p mat) ctx M a.signature = some a.address)
    (right : verify hashes (Signing.publicKey p mat) ctx' M' b.signature = some b.address)
    (inside : k < p.depth) (path : a.address.take k = b.address.take k) :
    (certificates p a.signature).take k = (certificates p b.signature).take k ∨
    Forged sha512 p mat t ctx M a.signature ∨ Forged sha512 p mat t ctx' M' b.signature ∨
    SecondSignature sha512 p mat t a b k := by
  by_cases first : Forged sha512 p mat t ctx M a.signature
  · exact .inr (.inl first)
  by_cases second : Forged sha512 p mat t ctx' M' b.signature
  · exact .inr (.inr (.inl second))
  by_cases twice : SecondSignature sha512 p mat t a b k
  · exact .inr (.inr (.inr twice))
  left
  apply List.ext_getElem?
  intro j
  by_cases before : j < k
  · obtain ⟨i, pk, σ, ha, ca⟩ := verified_child sha512 p mat t left first
      (show j < p.depth - 1 by omega)
    obtain ⟨i', pk', τ, hb, cb⟩ := verified_child sha512 p mat t right second
      (show j < p.depth - 1 by omega)
    have slot := congrArg (List.take j) path
    rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_of_lt before)] at slot
    have digit := congrArg (fun xs => xs[j]?) path
    simp only [List.getElem?_take_of_lt before, ha, hb, Option.some.injEq] at digit
    subst i'
    rw [← slot] at cb
    cases Option.some.inj (ca.key.symm.trans cb.key)
    have same : σ = τ := by
      exact Classical.byContradiction fun ne => twice ⟨j, before, i, pk, σ, τ, ne, slot,
        ha, hb, ca, cb⟩
    subst τ
    rw [List.getElem?_take_of_lt before, List.getElem?_take_of_lt before, ca.bytes, cb.bytes]
  · simp [List.getElem?_take, before]

/-- Two accepted payloads, possibly cut at different depths and rebuilt
from different stores. Both events are located in the rebuilt signatures. -/
theorem compact_prefix {a b : Accepted} {held held' : List Bytes}
    {ctx M payload ctx' M' payload' : Bytes} {k : Nat}
    (left : (step hashes ⟨Signing.publicKey p mat, held⟩ ctx M payload).1 = some a)
    (right : (step hashes ⟨Signing.publicKey p mat, held'⟩ ctx' M' payload').1 = some b)
    (inside : k < p.depth) (path : a.address.take k = b.address.take k) :
    (certificates p a.signature).take k = (certificates p b.signature).take k ∨
    Forged sha512 p mat t ctx M a.signature ∨ Forged sha512 p mat t ctx' M' b.signature ∨
    SecondSignature sha512 p mat t a b k :=
  verified_prefix sha512 p mat t (compact_detached _ left) (compact_detached _ right) inside path

/-- If the store holds the prefix of one accepted signature, a sender
can omit those levels of another on the same path in the absence of the
two events. The actual step rebuilds the sender's exact detached bytes. -/
theorem step_shared_path {a b : Accepted} {held : List Bytes} {ctx M ctx' M' : Bytes}
    {k : Nat}
    (left : verify hashes (Signing.publicKey p mat) ctx M a.signature = some a.address)
    (right : verify hashes (Signing.publicKey p mat) ctx' M' b.signature = some b.address)
    (stored : held.take k = (certificates p a.signature).take k)
    (inside : k < p.depth) (path : a.address.take k = b.address.take k)
    (first : ¬ Forged sha512 p mat t ctx M a.signature)
    (second : ¬ Forged sha512 p mat t ctx' M' b.signature)
    (unique : ¬ SecondSignature sha512 p mat t a b k) :
    (step hashes ⟨Signing.publicKey p mat, held⟩ ctx' M' (cut p k b.signature)).1 = some b := by
  have same := (verified_prefix sha512 p mat t left right inside path).resolve_right
    fun events => unique ((events.resolve_left first).resolve_left second)
  obtain ⟨key, _, _, pinned, _⟩ := (verify_iff _).mp right
  refine (accepted_iff _).mpr ⟨key, k, pinned, ?_, ?_, ?_, right⟩ <;>
    rw [(pinned_key pinned).1]
  · exact inside
  · exact stored.trans same

end Cylor.Crypto.V3.Compact
