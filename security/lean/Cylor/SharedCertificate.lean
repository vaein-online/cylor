/- What the last link below a shared parent certificate binds. -/
import Cylor.Compact

namespace Cylor.Crypto.V3.Compact

open Wire

variable (sha512 sha3 : Bytes → Signing.Fixed 64)

/-- The §4 link frame for a slot under a decoded key. -/
def linkInput (key : TrustedKey) (P : List Nat) (x : Digest64) : Bytes :=
  F [108, 105, 110, 107] [cfg key.profile, key.body.instanceId, pathEnc P, ofArray x.val]

/-- Two distinct link inputs for these two slots reach the endpoint
carried by the common certificate, after its digit and disclosure. -/
def LinkCollision (a b : TrustedKey) (P Q : List Nat) (cert : Bytes) : Prop :=
  ∃ x y, linkInput a P x ≠ linkInput b Q y ∧
    (sha3 (linkInput a P x)).val = (cert.drop 68).take 64 ∧
    (sha3 (linkInput b Q y)).val = (cert.drop 68).take 64

private theorem link_fields {key : TrustedKey} {P : List Nat}
    (valid : (publicKey key.profile).valid key.body) (slot : Slot key.profile)
    (path : slot.val = P) (x : Digest64) :
    ∀ y ∈ [cfg key.profile, key.body.instanceId, pathEnc P, ofArray x.val], Fits y := by
  subst P
  intro y mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · simp [Fits, cfg, be_length]
  · unfold Fits
    rw [show key.body.instanceId.length = 64 from valid.1]
    decide
  · exact pathEnc_fits (Nat.le_trans (Nat.le_of_lt slot.property.1) key.profile.high.isLt)
  · have len : (ofArray x.val).length = 64 := by
      simpa [ofArray, ByteArray.size] using x.property
    unfold Fits
    rw [len]
    decide

/-- Every successful walk has a last link, including the walk for digit zero. -/
private theorem last_link {p : Profile} {N : Digest64} {D : Descriptor} {P : List Nat}
    {R ctx M : Bytes} {cs : List (ChildRec (scheme (ofPure sha512 sha3) p N))}
    {m : MsgRec (scheme (ofPure sha512 sha3) p N)}
    (valid : (descriptor p).valid D)
    (ok : verifyFrom (scheme (ofPure sha512 sha3) p N) R ((descriptor p).put D)
      P cs m ctx M = true) :
    ∃ (slot : Slot p) (x : Digest64), slot.val = P ∧
      ofArray (link (ofPure sha512 sha3) N slot x).val = D.endpoint := by
  have chain : ∃ i r, (scheme (ofPure sha512 sha3) p N).chainOk
      ((descriptor p).put D) P i r = true := by
    cases cs <;> simp only [verifyFrom, levelOk, Bool.and_eq_true] at ok
    · exact ⟨_, _, ok.2.2⟩
    · exact ⟨_, _, ok.1.2.2⟩
  obtain ⟨i, r, checked⟩ := chain
  obtain ⟨slot, x, point, path, _, _, endpoint, walk⟩ :=
    (chainOk_iff _ p N valid).mp checked
  refine ⟨slot, Disclosure.forward (link (ofPure sha512 sha3) N slot) i x, path, ?_⟩
  rw [← Disclosure.forward_add _ x i 1] at walk
  change link (ofPure sha512 sha3) N slot _ = point at walk
  rw [walk, endpoint, array_roundtrip]

/-- Descend through the records above index `j`, then use the check
immediately below that certificate, even when it is the message check. -/
private theorem child_link {p : Profile} {N : Digest64} {R ctx M : Bytes}
    {m : MsgRec (scheme (ofPure sha512 sha3) p N)} {cert : Bytes}
    (cs : List Child) (j : Nat) (P : List Nat) (D : Bytes)
    (valid : ∀ c ∈ cs, (childRecord p).valid c)
    (ok : verifyFrom (scheme (ofPure sha512 sha3) p N) R D P
      (cs.map (childRec (ofPure sha512 sha3) p N)) m ctx M = true)
    (found : (cs.map (childRecord p).put)[j]? = some cert) :
    ∃ (slot : Slot p) (x : Digest64), slot.val = P ++ (cs.map Child.position).take (j + 1) ∧
      ofArray (link (ofPure sha512 sha3) N slot x).val = (cert.drop 68).take 64 := by
  induction cs generalizing j P D with
  | nil => simp at found
  | cons c cs ih =>
    simp only [List.map_cons, verifyFrom, Bool.and_eq_true, childRec] at ok
    cases j with
    | succ j =>
      simpa [List.append_assoc] using ih j (P ++ [c.position]) _ (fun b hb =>
        valid b (by simp [hb])) ok.2 (by simpa using found)
    | zero =>
      have vc := valid c (by simp)
      have vd := (child_position vc).2.1
      obtain ⟨slot, x, path, last⟩ := last_link sha512 sha3 vd ok.2
      refine ⟨slot, x, by simpa using path, ?_⟩
      have eq : (childRecord p).put c = cert := by simpa using found
      rw [last, ← eq]
      change c.next.endpoint = ((be 4 c.position ++ (c.disclosure ++
        ((c.next.endpoint ++ _) ++ _))).drop (4 + 64)).take 64
      rw [← List.drop_drop, List.drop_left' (be_length ..),
        List.drop_left' (show c.disclosure.length = 64 from vc.1.2.1),
        List.append_assoc, List.take_left' (show c.next.endpoint.length = 64 from vd.1)]

private theorem certificate_link {public ctx M sig cert : Bytes} {address : List Nat}
    {key : TrustedKey} {j : Nat} (pinned : TrustedKey.decode public = some key)
    (ok : verify (ofPure sha512 sha3) public ctx M sig = some address)
    (found : (certificates key.profile sig)[j]? = some cert) :
    ∃ (slot : Slot key.profile) (x : Digest64), slot.val = address.take (j + 1) ∧
      (sha3 (linkInput key slot.val x)).val = (cert.drop 68).take 64 := by
  obtain ⟨k, s, N, hk, hs, hN, typed, rfl⟩ := (verify_iff _).mp ok
  cases Option.some.inj (pinned.symm.trans hk)
  simp only [certificates, layout_signature hs] at found
  obtain ⟨slot, x, path, last⟩ := child_link sha512 sha3 s.children j [] _
    (Codec.accepted hs).1.1.2 typed found
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_map] at inside
  refine ⟨slot, x, ?_, ?_⟩
  · rw [Signature.address, List.take_append_of_le_length (by simpa using inside)]
    simpa using path
  · have id : N.val = toArray key.body.instanceId := by
      unfold digest? at hN
      split at hN
      · exact congrArg Subtype.val (Option.some.inj hN).symm
      · contradiction
    rw [link_eq, id, array_roundtrip] at last
    exact last

/-- A common certificate binds the profile, instance value and complete
path to its child, up to a collision at that child's endpoint. The
certificate need not occur at the same depth in the two signatures. -/
theorem shared_certificate {public public' ctx ctx' M M' sig sig' cert : Bytes}
    {a b : TrustedKey} {P Q : List Nat} {i j : Nat}
    (ha : TrustedKey.decode public = some a) (hb : TrustedKey.decode public' = some b)
    (left : verify (ofPure sha512 sha3) public ctx M sig = some P)
    (right : verify (ofPure sha512 sha3) public' ctx' M' sig' = some Q)
    (first : (certificates a.profile sig)[i]? = some cert)
    (second : (certificates b.profile sig')[j]? = some cert) :
    (a.profile = b.profile ∧ a.body.instanceId = b.body.instanceId ∧
      P.take (i + 1) = Q.take (j + 1)) ∨
    LinkCollision sha3 a b (P.take (i + 1)) (Q.take (j + 1)) cert := by
  obtain ⟨s, x, ps, hx⟩ := certificate_link sha512 sha3 ha left first
  obtain ⟨t, y, qt, hy⟩ := certificate_link sha512 sha3 hb right second
  rw [← ps, ← qt]
  by_cases same : linkInput a s.val x = linkInput b t.val y
  · have fields := (F_inj (by decide) (by decide) (by simp) (by simp)
      (link_fields (TrustedKey.accepted ha).1 s rfl x)
      (link_fields (TrustedKey.accepted hb).1 t rfl y) same).2
    simp only [List.cons.injEq, cfg, List.append_cancel_left_eq] at fields
    obtain ⟨⟨byte, _⟩, id, path, _⟩ := fields
    have digitBound {p : Profile} (slot : Slot p) (i) (hi : i ∈ slot.val) :=
      Nat.lt_of_lt_of_le (slot.property.2 i hi) p.width_le
    exact .inl ⟨by rw [← Profile.decode_byte a.profile, byte, Profile.decode_byte],
      id, pathEnc_inj _ _ (digitBound s) (digitBound t) path⟩
  · exact .inr ⟨x, y, same, hx, hy⟩

private theorem omitted_cut {p : Profile} {sig : Bytes} {s : Signature} {k : Nat}
    (hs : (signature p).decode sig = some s) (inside : k < p.depth) :
    omitted p (cut p k sig).length = some k := by
  refine omitted_iff.mpr ⟨inside, ?_⟩
  by_cases zero : k = 0
  · simp [cut, sent, zero, (Codec.accepted hs).2.2]
  · simp only [cut, sent, if_neg zero, List.length_drop, (Codec.accepted hs).2.2]
    change _ = 1 + ((p.depth - 1) * (childRecord p).size + (messageRecord p).size) - _
    have sum := congrArg (· * (childRecord p).size)
      (Nat.sub_add_cancel (show k ≤ p.depth - 1 by omega))
    simp only [Nat.add_mul] at sum
    omega

/-- The nonempty prefix actually reused by a step came from an accepted
signature, possibly under another key. Apply the binding at its last child. -/
theorem reused_prefix {st : State} {public ctx M sig ctx' M' payload : Bytes}
    {a b : TrustedKey} {P : List Nat} {out : Accepted} {k : Nat}
    (ha : TrustedKey.decode public = some a) (hb : TrustedKey.decode st.key = some b)
    (left : verify (ofPure sha512 sha3) public ctx M sig = some P)
    (right : (step (ofPure sha512 sha3) st ctx' M' payload).1 = some out)
    (count : omitted b.profile payload.length = some (k + 1))
    (held : st.held.take (k + 1) = (certificates a.profile sig).take (k + 1)) :
    (a.profile = b.profile ∧ a.body.instanceId = b.body.instanceId ∧
      P.take (k + 1) = out.address.take (k + 1)) ∨
    ∃ cert, st.held[k]? = some cert ∧
      LinkCollision sha3 a b (P.take (k + 1)) (out.address.take (k + 1)) cert := by
  obtain ⟨key, j, pinned, inside, cutAt, reused, ok⟩ := (accepted_iff _).mp right
  cases Option.some.inj (hb.symm.trans pinned)
  obtain ⟨key, s, _, hk, hs, _⟩ := (verify_iff _).mp ok
  cases Option.some.inj (hb.symm.trans hk)
  rw [cutAt, omitted_cut hs inside] at count
  cases Option.some.inj count
  have size : (certificates b.profile out.signature).length = b.profile.depth - 1 := by
    simpa [certificates, layout_signature hs] using
      (show s.children.length = b.profile.depth - 1 from (Codec.accepted hs).1.1.1)
  have last := List.getElem?_eq_getElem
    (show k < (certificates b.profile out.signature).length by omega)
  have first := congrArg (fun cs => cs[k]?) held
  have second := congrArg (fun cs => cs[k]?) reused
  simp only [List.getElem?_take, Nat.lt_succ_self, if_true, last] at first second
  exact (shared_certificate sha512 sha3 ha hb left ok (first.symm.trans second) last).imp
    id fun collision => ⟨_, second, collision⟩

end Cylor.Crypto.V3.Compact

namespace Cylor.Crypto.V3.Instance

open Wire

variable (hashes : Hashes Id)

/-- HKDF-Extract collides on the two seeds, or HKDF-Expand gives the
same instance value under two distinct pseudorandom keys. -/
def DerivationCollision (p q : Profile) (x y : Digest64) : Prop :=
  let u := extract hashes x
  let v := extract hashes y
  (x ≠ y ∧ u = v) ∨
    (u ≠ v ∧ hashes.expand64 u (seedInfo (ofArray "instance".toUTF8) (rootSlot p) []) =
      hashes.expand64 v (seedInfo (ofArray "instance".toUTF8) (rootSlot q) []))

private theorem generated_id {p : Profile} {x : Digest64} {r : Root} {a : TrustedKey}
    (generated : root hashes (derive hashes p x) = some r)
    (decoded : TrustedKey.decode r.bytes = some a) :
    a.body.instanceId = ofArray (instanceId hashes p (extract hashes x)).val := by
  obtain ⟨_, hr, hk⟩ := root_correct hashes (derive hashes p x)
  cases Option.some.inj (generated.symm.trans hr)
  cases Option.some.inj (decoded.symm.trans hk)
  rfl

/-- The instance values here are read back from two generated public keys.
Arbitrary pinned keys need not have been generated at all. -/
theorem instance_collision {p q : Profile} {x y : Digest64} {r s : Root} {a b : TrustedKey}
    (different : x ≠ y)
    (left : root hashes (derive hashes p x) = some r)
    (right : root hashes (derive hashes q y) = some s)
    (ha : TrustedKey.decode r.bytes = some a) (hb : TrustedKey.decode s.bytes = some b)
    (same : a.body.instanceId = b.body.instanceId) : DerivationCollision hashes p q x y := by
  by_cases eq : extract hashes x = extract hashes y
  · exact .inl ⟨different, eq⟩
  · rw [generated_id hashes left ha, generated_id hashes right hb] at same
    have bytes := congrArg toArray same
    rw [bytes_roundtrip, bytes_roundtrip] at bytes
    exact .inr ⟨eq, Subtype.ext bytes⟩

end Cylor.Crypto.V3.Instance
