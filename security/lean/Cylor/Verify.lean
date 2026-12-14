/-
Cylor v3 §5, offline verification. Input: the pinned key bytes, the exact
context and message, one detached signature. Output: the authenticated
address, or `none` for `invalid`.
Result: with deterministic hashes, these bytes are accepted exactly when
`verifyFrom` accepts their records under the concrete `scheme` below.
-/
import Cylor.Setup
import Cylor.TraceAuthentication

namespace Cylor

/-- The typed verifier accepts only a context and message that can be framed. -/
theorem verifyFrom_fits (S : Scheme) (R : Bytes) :
    ∀ (cs : List (ChildRec S)) (D : Bytes) (P : List Nat) (m : MsgRec S) (ctx M : Bytes),
      verifyFrom S R D P cs m ctx M = true → Fits ctx ∧ Fits M := by
  intro cs
  induction cs with
  | nil =>
    intro D P m ctx M h
    simp only [verifyFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩
  | cons c cs ih =>
    intro D P m ctx M h
    simp only [verifyFrom, Bool.and_eq_true] at h
    exact ih _ _ m ctx M h.2

end Cylor

namespace Cylor.Crypto.V3

open Wire

section Run

variable {m : Type → Type} [Monad m] (hashes : Hashes m) (p : Profile) (N : Digest64)

/-- §5 steps 2 to 4 at one level. Every test before the XMSS call is a
length or range test. The chain walk comes last: a record that fails XMSS
costs no link, whatever position it claims. -/
def verifyLevel (D : Descriptor) (P : List Nat) (i : Nat) (r input : Bytes)
    (sig : XmssSignature) : m Bool :=
  match select? p D i, slot? p P, digest? (toArray D.endpoint), digest? (toArray r) with
  | some sel, some slot, some point, some x =>
    if h : i < p.width then do
      let key := (xmssKey p).put sel.key
      if ← Xmss.verify hashes p key sel.leaf.val input ((xmssSignature p).put sig) then
        verifyDisclosure hashes N slot point ⟨i, h⟩ x
      else pure false
    else pure false
  | _, _, _, _ => pure false

/-- §5 steps 2 to 5 from slot `P` with descriptor `D`: the child records
in root-to-leaf order, then the message record. A child descriptor is
adopted only after its own record has passed. -/
def verifyRecords (R ctx M : Bytes) :
    Descriptor → List Nat → List Child → Message → m Bool
  | D, P, [], x =>
    verifyLevel hashes p N D P x.position x.disclosure
      (msgInput R P x.position x.disclosure ctx M) x.sig
  | D, P, c :: cs, x => do
    let input := childInput R P c.position c.disclosure ((descriptor p).put c.next)
    if ← verifyLevel hashes p N D P c.position c.disclosure input c.sig then
      verifyRecords R ctx M c.next (P ++ [c.position]) cs x
    else pure false

/-- §5 Verify. The pinned key alone supplies the profile. Both decoders
compare the total length with the profile's size before reading a field,
and leave no trailing byte. `R` is the hash of the key bytes as received.
`none` is the verdict `invalid`. A provider failure travels through `m`. -/
def verify (publicKey context message signature : Bytes) : m (Option (List Nat)) :=
  match TrustedKey.decode publicKey with
  | none => pure none
  | some key =>
    match (Wire.signature key.profile).decode signature,
        digest? (toArray key.body.instanceId) with
    | some sig, some N =>
      if Fits context ∧ Fits message then do
        let R ← rootId hashes publicKey
        if ← verifyRecords hashes key.profile N (ofArray R.val) context message
            key.body.root [] sig.children sig.message then
          pure (some sig.address)
        else pure none
      else pure none
    | _, _ => pure none

end Run

section Related

variable {m n : Type → Type} [Monad m] [Monad n] (R : Related m n) {h : Hashes m}
  {k : Hashes n} (same : R.Providers h k)
include same

theorem verifyLevel_related (p : Profile) (N : Digest64) (D : Descriptor) (P : List Nat)
    (i : Nat) (r input : Bytes) (sig : XmssSignature) :
    R.rel (verifyLevel h p N D P i r input sig) (verifyLevel k p N D P i r input sig) := by
  unfold verifyLevel
  split
  · split
    · refine R.bind (Xmss.verify_related R same _ _ _ _ _) fun _ => ?_
      split
      · exact verifyDisclosure_related R same _ _ _ _ _
      · exact R.pure _
    · exact R.pure _
  · exact R.pure _

theorem verifyRecords_related (p : Profile) (N : Digest64) (root ctx M : Bytes) :
    ∀ (cs : List Child) (D : Descriptor) (P : List Nat) (x : Message),
      R.rel (verifyRecords h p N root ctx M D P cs x) (verifyRecords k p N root ctx M D P cs x)
  | [], _, _, _ => verifyLevel_related R same _ _ _ _ _ _ _ _
  | c :: cs, D, P, x => by
    unfold verifyRecords
    refine R.bind (verifyLevel_related R same _ _ _ _ _ _ _ _) fun _ => ?_
    split
    · exact verifyRecords_related p N root ctx M cs _ _ x
    · exact R.pure _

/-- **The verifier keeps what its provider keeps.** Run §5 Verify under two
providers whose answers to every input are related. The two runs are
related in the same way. Every digest the verifier asks for goes through
here: the root identifier, the XMSS message hash, the WOTS+ chains, the
L-tree, the Merkle path and the disclosure links. -/
theorem verify_related (publicKey context message signature : Bytes) :
    R.rel (verify h publicKey context message signature)
      (verify k publicKey context message signature) := by
  unfold verify
  split
  · exact R.pure _
  · split
    · split
      · refine R.bind (same.sha3_512 _) fun _ =>
          R.bind (verifyRecords_related R same _ _ _ _ _ _ _ _ _) fun _ => ?_
        split <;> exact R.pure _
      · exact R.pure _
    · exact R.pure _

end Related

/-- The parameters of the typed verifier, made concrete for one profile and
instance value. Keys and signatures are their wire bytes. -/
def scheme (hashes : Hashes Id) (p : Profile) (N : Digest64) : Scheme where
  XPk := Bytes
  XSig := Bytes
  b := p.width
  s := 2 ^ height p.width
  xverify := fun key q input sig => Xmss.verify hashes p key q input sig
  keyOf := fun D t => do
    let d ← (descriptor p).decode D
    (xmssKey p).encode (← d.blocks[t]?)
  chainOk := fun D P i r =>
    match (descriptor p).decode D, slot? p P, digest? (toArray r) with
    | some d, some slot, some x =>
      match digest? (toArray d.endpoint) with
      | some point =>
        if h : i < p.width then verifyDisclosure hashes N slot point ⟨i, h⟩ x else false
      | none => false
    | _, _, _ => false

section Deterministic

variable (hashes : Hashes Id) (p : Profile) (N : Digest64)

private theorem descriptor_decode {D : Descriptor} (ok : (descriptor p).valid D) :
    (descriptor p).decode ((descriptor p).put D) = some D :=
  Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨ok, rfl⟩)

theorem verifyLevel_eq {D : Descriptor} (ok : (descriptor p).valid D) (P : List Nat) (i : Nat)
    (r input : Bytes) (sig : XmssSignature) :
    verifyLevel hashes p N D P i r input sig =
      levelOk (scheme hashes p N) ((descriptor p).put D) P i r input
        ((xmssSignature p).put sig) := by
  have dec := descriptor_decode p ok
  by_cases hi : i < p.width
  · have inside := block_in_range ok hi
    have key : (xmssKey p).encode D.blocks[i / 2 ^ height p.width] =
        some ((xmssKey p).put D.blocks[i / 2 ^ height p.width]) :=
      Codec.encode_iff.mpr ⟨ok.2.2 _ (List.getElem_mem inside), rfl⟩
    have sel : select? p D i = some ⟨⟨i / 2 ^ height p.width, key_in_range p.low.isLt hi⟩,
        ⟨i % 2 ^ height p.width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
        D.blocks[i / 2 ^ height p.width]⟩ := dif_pos ⟨hi, ok⟩
    unfold verifyLevel
    rw [sel]
    simp only [levelOk, scheme, dec, hi, decide_true, Bool.true_and, Option.bind_eq_bind,
      Option.some_bind, List.getElem?_eq_getElem inside, key, dite_true]
    cases hs : slot? p P <;> cases he : digest? (toArray D.endpoint) <;>
      cases hr : digest? (toArray r) <;>
      simp only [he, Bool.and_false, Id.pure_eq, Id.bind_eq]
    split <;> rename_i h <;> simp [h]
  · have sel : select? p D i = none := dif_neg fun h => hi h.1
    unfold verifyLevel
    rw [sel]
    simp [levelOk, scheme, hi]

/-- A parsed child record, as the typed verifier reads it. -/
def childRec (c : Child) : ChildRec (scheme hashes p N) :=
  ⟨c.position, c.disclosure, (descriptor p).put c.next, (xmssSignature p).put c.sig⟩

/-- A parsed message record, as the typed verifier reads it. -/
def msgRec (x : Message) : MsgRec (scheme hashes p N) :=
  ⟨x.position, x.disclosure, (xmssSignature p).put x.sig⟩

private theorem fits64 {x : Bytes} (h : x.length = 64) : Fits x := by
  unfold Fits
  rw [h]
  decide

private theorem descriptor_fits {D : Descriptor} (ok : (descriptor p).valid D) :
    Fits ((descriptor p).put D) := by
  unfold Fits
  rw [(descriptor p).length ok, descriptor_size]
  change 64 + 132 * keys (width p.low.val) < 256 ^ 8
  have := (packing_ok p.low.val p.low.isLt).2.2.2.2
  omega

/-- The walk over parsed records is the typed verifier on the same records. -/
theorem verifyRecords_eq (R ctx M : Bytes) (fits : Fits ctx ∧ Fits M) :
    ∀ (cs : List Child) (D : Descriptor) (P : List Nat) (x : Message),
      (descriptor p).valid D → (∀ c ∈ cs, (childRecord p).valid c) →
      (messageRecord p).valid x →
      verifyRecords hashes p N R ctx M D P cs x =
        verifyFrom (scheme hashes p N) R ((descriptor p).put D) P
          (cs.map (childRec hashes p N)) (msgRec hashes p N x) ctx M := by
  intro cs
  induction cs with
  | nil =>
    intro D P x ok _ okx
    simp [verifyRecords, verifyFrom, msgRec, verifyLevel_eq hashes p N ok,
      fits64 okx.1.2.1, fits.1, fits.2]
  | cons c cs ih =>
    intro D P x ok oks okx
    have okc := oks c (by simp)
    have next := ih c.next (P ++ [c.position]) x okc.1.2.2.1
      (fun c' h => oks c' (by simp [h])) okx
    simp only [verifyRecords, Id.bind_eq, verifyLevel_eq hashes p N ok, next, List.map_cons,
      verifyFrom, childRec, fits64 okc.1.2.1, descriptor_fits p okc.1.2.2.1, decide_true,
      Bool.true_and]
    split <;> rename_i h <;> simp [h]

/-- Once the key and the signature have parsed, the verdict on the bytes
is the verdict of the typed verifier on the parsed records. -/
private theorem verify_decoded {publicKey ctx M signature : Bytes} {key : TrustedKey}
    {sig : Signature} {N : Digest64} (hk : TrustedKey.decode publicKey = some key)
    (hs : (Wire.signature key.profile).decode signature = some sig)
    (hN : digest? (toArray key.body.instanceId) = some N) :
    verify hashes publicKey ctx M signature =
      if verifyFrom (scheme hashes key.profile N) (ofArray (rootId hashes publicKey).val)
          ((descriptor key.profile).put key.body.root) []
          (sig.children.map (childRec hashes key.profile N))
          (msgRec hashes key.profile N sig.message) ctx M = true
      then some sig.address else none := by
  have root := (TrustedKey.accepted hk).1.2
  have parsed := (Codec.accepted hs).1
  simp only [verify, hk, hs, hN]
  by_cases fits : Fits ctx ∧ Fits M
  · rw [if_pos fits]
    simp only [Id.bind_eq, Id.pure_eq]
    rw [verifyRecords_eq hashes key.profile N _ ctx M fits sig.children key.body.root []
      sig.message root parsed.1.2 parsed.2]
  · rw [if_neg fits, if_neg fun h => fits (verifyFrom_fits _ _ _ _ _ _ _ _ h)]
    rfl

/-- **Accepted bytes are accepted records.** The bytes verify at an
address exactly when the pinned key and the signature decode under the
key's profile, the typed verifier accepts the decoded records from the
root, and the address lists their positions. -/
theorem verify_iff {publicKey ctx M signature : Bytes} {address : List Nat} :
    verify hashes publicKey ctx M signature = some address ↔
    ∃ key sig N, TrustedKey.decode publicKey = some key ∧
      (Wire.signature key.profile).decode signature = some sig ∧
      digest? (toArray key.body.instanceId) = some N ∧
      verifyFrom (scheme hashes key.profile N) (ofArray (rootId hashes publicKey).val)
        ((descriptor key.profile).put key.body.root) []
        (sig.children.map (childRec hashes key.profile N))
        (msgRec hashes key.profile N sig.message) ctx M = true ∧
      address = sig.address := by
  constructor
  · intro h
    cases hk : TrustedKey.decode publicKey with
    | none => simp [verify, hk] at h
    | some key =>
      cases hs : (Wire.signature key.profile).decode signature with
      | none => simp [verify, hk, hs] at h
      | some sig =>
        cases hN : digest? (toArray key.body.instanceId) with
        | none => simp [verify, hk, hs, hN] at h
        | some N =>
          rw [verify_decoded hashes hk hs hN] at h
          split at h
          · rename_i accepted
            exact ⟨key, sig, N, rfl, hs, hN, accepted, (Option.some.inj h).symm⟩
          · contradiction
  · rintro ⟨key, sig, N, hk, hs, hN, accepted, rfl⟩
    rw [verify_decoded hashes hk hs hN, if_pos accepted]

/-- **Disclosure checking.** The chain parameter of `scheme` holds exactly
when hashing the disclosure `i + 1` times under `Link(P, ·)` gives the
endpoint in the descriptor. -/
theorem chainOk_iff {D : Descriptor} (ok : (descriptor p).valid D) {P : List Nat} {i : Nat}
    {r : Bytes} :
    (scheme hashes p N).chainOk ((descriptor p).put D) P i r = true ↔
    ∃ (slot : Slot p) (x point : Digest64), slot.val = P ∧ i < p.width ∧
      x.val = toArray r ∧ point.val = toArray D.endpoint ∧
      Disclosure.forward (link hashes N slot) (i + 1) x = point := by
  have unique {bytes : ByteArray} {d : Digest64} : digest? bytes = some d ↔ d.val = bytes := by
    unfold digest?
    split
    · simp [Subtype.ext_iff, eq_comm]
    · rename_i bad
      exact iff_of_false (by simp) fun h => bad (h ▸ d.property)
  have slotOf {slot : Slot p} : slot? p P = some slot ↔ slot.val = P := by
    unfold slot?
    split
    · simp [Subtype.ext_iff, eq_comm]
    · rename_i bad
      exact iff_of_false (by simp) fun h => bad (h ▸ slot.property)
  simp only [scheme, descriptor_decode p ok]
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i d slot x hd hs hx
    cases Option.some.inj hd
    split at h <;> try contradiction
    rename_i point hp
    split at h <;> try contradiction
    rename_i hi
    exact ⟨slot, x, point, slotOf.mp hs, hi, unique.mp hx, unique.mp hp,
      (verifyDisclosure_iff hashes N slot point ⟨i, hi⟩ x).mp h⟩
  · rintro ⟨slot, x, point, hs, hi, hx, hp, reach⟩
    simp only [slotOf.mpr hs, unique.mpr hx, unique.mpr hp, dif_pos hi]
    exact (verifyDisclosure_iff hashes N slot point ⟨i, hi⟩ x).mpr reach

end Deterministic

/-- **XMSS before the chain.** A level whose XMSS check answers false
answers false, whatever the provider does on other calls. Take a provider
whose SHA3-512 always fails: a single link would have made the whole level
fail instead. -/
theorem xmss_first (hashes : Hashes Option) (p : Profile) (N : Digest64) {D : Descriptor}
    {P : List Nat} {i : Nat} {r input : Bytes} {sig : XmssSignature} {sel : Selection p}
    (selected : select? p D i = some sel)
    (rejected : Xmss.verify hashes p ((xmssKey p).put sel.key) sel.leaf.val input
      ((xmssSignature p).put sig) = some false) :
    verifyLevel hashes p N D P i r input sig = some false := by
  unfold verifyLevel
  rw [selected]
  split
  · rename_i same _ _ _
    cases Option.some.inj same
    split
    · simp [rejected]
    · rfl
  · rfl

/-- **Then the chain.** The other half: with a provider whose SHA3-512
always fails, a level whose XMSS check answers true fails. It asked for
a link. -/
theorem chain_after_xmss (hashes : Hashes Option) (dead : ∀ x, hashes.sha3_512 x = none)
    (p : Profile) (N : Digest64) {D : Descriptor} {P : List Nat} {i : Nat} {r input : Bytes}
    {sig : XmssSignature} {sel : Selection p} {slot : Slot p} {x point : Digest64}
    (selected : select? p D i = some sel) (addressed : slot? p P = some slot)
    (endpoint : digest? (toArray D.endpoint) = some point)
    (disclosed : digest? (toArray r) = some x)
    (passed : Xmss.verify hashes p ((xmssKey p).put sel.key) sel.leaf.val input
      ((xmssSignature p).put sig) = some true) :
    verifyLevel hashes p N D P i r input sig = none := by
  have hi : i < p.width := ((select_iff p D i).mp (by simp [selected])).1
  unfold verifyLevel
  rw [selected, addressed, endpoint, disclosed]
  simp [hi, passed, verifyDisclosure, Disclosure.forward, link, dead]

/-- The pinned bytes of an honest key decode to its own profile, instance
value and root descriptor. -/
theorem pinned_key {p : Profile} {mat : Signing.Material} {key : TrustedKey}
    (h : TrustedKey.decode (Signing.publicKey p mat) = some key) :
    key.profile = p ∧ key.body.instanceId = mat.instanceId.val ∧
    (descriptor key.profile).put key.body.root = Signing.desc p mat [] := by
  obtain ⟨valid, eq⟩ := Codec.encode_iff.mp (TrustedKey.decode_iff.mp h)
  change Signing.publicKey p mat = (be 4 3 ++ [key.profile.toByte]) ++
    (key.body.instanceId ++ (descriptor key.profile).put key.body.root) at eq
  simp only [Signing.publicKey, List.append_assoc] at eq
  obtain ⟨_, eq⟩ := List.append_inj eq rfl
  simp only [List.singleton_append, List.cons.injEq] at eq
  obtain ⟨byte, eq⟩ := eq
  obtain ⟨inst, desc⟩ := List.append_inj eq (mat.instanceId.property.trans valid.1.symm)
  have profile : key.profile = p := by
    rw [← Profile.decode_byte key.profile, ← byte, Profile.decode_byte]
  exact ⟨profile, inst.symm, desc.symm⟩

/-- The signer's instance value in the form the hash provider takes. -/
def instanceOf (mat : Signing.Material) : Digest64 :=
  ⟨toArray mat.instanceId.val, by simp [toArray, ByteArray.size, mat.instanceId.property]⟩

/-- With a signer's key pinned, accepted bytes decode to records that the
typed verifier accepts from the signer's own root. -/
private theorem pinned_records (sha512 : Bytes → Signing.Fixed 64) (p : Profile)
    (mat : Signing.Material) {ctx M signature : Bytes} {address : List Nat}
    (accepted : verify (ofPure sha512 mat.rootHash) (Signing.publicKey p mat) ctx M signature =
      some address) :
    ∃ sig, (Wire.signature p).decode signature = some sig ∧ address = sig.address ∧
      verifyFrom
        (Signing.verifier p (scheme (ofPure sha512 mat.rootHash) p (instanceOf mat)))
        (Signing.root p mat) (Signing.desc p mat []) []
        (sig.children.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
        (msgRec (ofPure sha512 mat.rootHash) p (instanceOf mat) sig.message) ctx M = true := by
  obtain ⟨key, sig, N, hk, hs, hN, typed, rfl⟩ := (verify_iff _).mp accepted
  obtain ⟨profile, inst, desc⟩ := pinned_key hk
  rcases key with ⟨q, body⟩
  change q = p at profile
  subst q
  have same : N = instanceOf mat := by
    unfold digest? at hN
    split at hN
    · exact (Option.some.inj hN).symm.trans (Subtype.ext (congrArg toArray inst))
    · contradiction
  subst same
  rw [root_eq, desc] at typed
  exact ⟨sig, hs, rfl, typed⟩

/-- **Accepted bytes are authentic.** Pin the key bytes of a signer and
take any of its signing traces. If the bytes verify at an address, the
signer entered XMSS for this exact context and message at that address,
or one record of this very signature is a forgery: the real XMSS verifier
accepts it under a key in one of the signer's descriptors, on an input
that slot never signed. -/
theorem verify_authentic (sha512 : Bytes → Signing.Fixed 64) (p : Profile)
    (mat : Signing.Material) (t : Signing.Trace) {ctx M signature : Bytes}
    {address : List Nat}
    (accepted : verify (ofPure sha512 mat.rootHash) (Signing.publicKey p mat) ctx M signature =
      some address) :
    ∃ sig, (Wire.signature p).decode signature = some sig ∧ address = sig.address ∧
      ((⟨address, some ⟨ctx, M⟩⟩ ∈ Signing.calls p t ∧ address.length = p.depth) ∨
        ForgedIn (scheme (ofPure sha512 mat.rootHash) p (instanceOf mat))
          (Signing.honest p mat t) []
          (sig.children.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
          (msgRec (ofPure sha512 mat.rootHash) p (instanceOf mat) sig.message) ctx M) := by
  obtain ⟨sig, hs, rfl, typed⟩ := pinned_records sha512 p mat accepted
  refine ⟨sig, hs, rfl, ?_⟩
  rcases Signing.extract_located p mat t _ _ _ ctx M typed with ⟨call, _, depth⟩ | forged
  · left
    simp only [childRec, msgRec, List.map_map, Function.comp_def, List.length_map] at call depth
    exact ⟨call, by simpa [Signature.address] using depth⟩
  · exact .inr forged

/-- **Accepted certificates carry what the signer signed.** With the same
pinned key: if the bytes verify, each parent certificate in them names a
child invocation in the signer's log, at the path the certificate opens,
and it carries the signer's own disclosure and descriptor for that child.
Otherwise one record of this very signature is a forgery. `before` are the
certificates above `c`. The certificate's XMSS signature bytes are not
compared with what the signer released. -/
theorem verify_certified (sha512 : Bytes → Signing.Fixed 64) (p : Profile)
    (mat : Signing.Material) (t : Signing.Trace) {ctx M signature : Bytes}
    {address : List Nat}
    (accepted : verify (ofPure sha512 mat.rootHash) (Signing.publicKey p mat) ctx M signature =
      some address) :
    ∃ sig, (Wire.signature p).decode signature = some sig ∧ address = sig.address ∧
      ((∀ (before : List Child) (c : Child) (after : List Child),
          sig.children = before ++ c :: after →
          ⟨before.map (·.position) ++ [c.position], none⟩ ∈ Signing.calls p t ∧
            c.disclosure = Signing.disclosure mat (before.map (·.position)) c.position ∧
            (descriptor p).put c.next =
              Signing.desc p mat (before.map (·.position) ++ [c.position])) ∨
        ForgedIn (scheme (ofPure sha512 mat.rootHash) p (instanceOf mat))
          (Signing.honest p mat t) []
          (sig.children.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
          (msgRec (ofPure sha512 mat.rootHash) p (instanceOf mat) sig.message) ctx M) := by
  obtain ⟨sig, hs, rfl, typed⟩ := pinned_records sha512 p mat accepted
  refine ⟨sig, hs, rfl, ?_⟩
  rcases Signing.certified_located p mat t _ _ _ ctx M typed with signed | forged
  · left
    intro before c after h
    have logged := signed
      (before.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
      (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat) c)
      (after.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
      (by rw [h, List.map_append, List.map_cons])
    simpa only [childRec, List.map_map, Function.comp_def] using logged
  · exact .inr forged

end Cylor.Crypto.V3
