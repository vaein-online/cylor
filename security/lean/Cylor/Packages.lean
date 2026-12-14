/-
History revision 2 on real v3 signature bytes. A reader pins the key bytes
and one application. The only signature check is `V3.verify` on the
revision 2 context rebuilt from the package's own index and commitment.
Result: an accepted record carries the address that check returned, and
the reader built here meets the acceptance contract of `Accepted`.
-/
import Cylor.Accepted

namespace Cylor.History

open Wire Crypto

open Reader (Head Endpoint Record)

/-- What one history pins: the key bytes as received, their decoding, the
root identifier `R` and the exact application context. -/
structure Pin where
  publicKey : Bytes
  key : TrustedKey
  root : Digest64
  app : Bytes

variable {m : Type → Type} [Monad m]

/-- Decode the key once and hash the bytes as received. -/
def pin (hashes : Hashes m) (publicKey app : Bytes) : m (Option Pin) :=
  match TrustedKey.decode publicKey with
  | none => pure none
  | some key => do return some ⟨publicKey, key, ← V3.rootId hashes publicKey, app⟩

/-- A pin made by `pin` holds the bytes it was given, their decoding and
their root identifier. -/
theorem pin_decoded {hashes : Hashes Id} {publicKey app : Bytes} {made : Pin}
    (h : pin hashes publicKey app = some made) :
    made.publicKey = publicKey ∧ made.app = app ∧
      TrustedKey.decode publicKey = some made.key ∧ made.root = V3.rootId hashes publicKey := by
  unfold pin at h
  split at h
  · contradiction
  · rename_i key decoded
    cases h
    exact ⟨rfl, rfl, decoded, rfl⟩

/-- `R`, the application and SHA3-512 as the history hash. -/
def Pin.domain (hashes : Hashes m) (pin : Pin) : DomainM m :=
  ⟨ofArray pin.root.val, pin.app, fun x => do return ofArray (← hashes.sha3_512 (toArray x)).val⟩

/-- The verifier of revision 2 over real signature bytes. The bytes it
checks are the canonical bytes of the decoded signature, which are the
bytes of the package. It accepts only at the address `V3.verify` returned. -/
def Pin.verifier (hashes : Hashes m) (pin : Pin) : Verifier m where
  profile := pin.key.profile
  domain := pin.domain hashes
  verify x doc sig := do
    match ← V3.verify hashes pin.publicKey x doc ((signature pin.key.profile).put sig) with
    | some address => return decide (address = sig.address)
    | none => return false

/-- Authenticate one record and compute its endpoint: the signed index and
predecessor, the next commitment and the ordinal of the verified address.
The rules on genesis and on the ordinal are the reader's, in `judge`. -/
def endpoint (v : Verifier m) (r : Record) : m (Option Endpoint) := do
  let some pkg := (historyPackage v.profile).decode r.package | return none
  let d := v.domain
  let x := context d pkg.index pkg.before
  let doc := r.document
  unless d.root.length = 64 ∧ Fits d.app ∧ Fits x ∧ Fits doc do return none
  unless ← v.verify x doc pkg.sig do return none
  let digest ← d.hash (documentInput d x doc)
  let c ← d.hash (stepInput d pkg.index pkg.before ⟨pathEnc pkg.sig.address, digest⟩)
  return some ⟨pkg.index, pkg.before, c, ordinal v.profile pkg.sig.address⟩

/-- Reader rule 1 on an authenticated endpoint: index 0 must name the
genesis commitment, and an index needs that many earlier positions. -/
def judge (genesis : Bytes) : Option Endpoint → Inspection
  | none => .invalid
  | some e =>
    if e.k = 0 ∧ e.before ≠ genesis then .invalid
    else if e.k > e.ordinal then .impossible
    else .verified e

/-- ASCII history-randomized-v2. -/
def randomizedLabel : Bytes :=
  [104, 105, 115, 116, 111, 114, 121, 45, 114, 97, 110, 100, 111, 109, 105, 122, 101, 100, 45,
    118, 50]

/-- The explicit wrapping of a predictable document. The caller draws the
32 random bytes, signs the result as the exact document and keeps it. No
signing or reading operation applies or removes this frame. -/
def randomized (random body : Bytes) : Bytes := F randomizedLabel [random, body]

/-- The wrapped document determines the random bytes and the body. -/
theorem randomized_inj {random random' body body' : Bytes}
    (hr : Fits random) (hr' : Fits random') (hb : Fits body) (hb' : Fits body')
    (same : randomized random body = randomized random' body') :
    random = random' ∧ body = body' := by
  have label : Fits randomizedLabel := by unfold Fits; decide
  have fields := (F_inj label label (by simp) (by simp)
    (by simpa [FitFields] using And.intro hr hb) (by simpa [FitFields] using And.intro hr' hb')
    same).2
  simpa using fields

section Deterministic

/-- The comparison's inspection is `endpoint` followed by the reader's
two rules. Both read the same package and make the same signature check. -/
theorem inspect_endpoint (v : Verifier Id) (r : Record) :
    inspect v r = judge (Publisher.genesis v.domain) (endpoint v r) := by
  simp only [inspect, endpoint, judge, bind, pure, initialHead, Publisher.genesis]
  cases (historyPackage v.profile).decode r.package with
  | none => rfl
  | some pkg =>
    by_cases lengths : v.domain.root.length = 64 ∧ Fits v.domain.app ∧
        Fits (context v.domain pkg.index pkg.before) ∧ Fits r.document
    · cases verified : v.verify (context v.domain pkg.index pkg.before) r.document pkg.sig
      · simp only [lengths, verified]
        rfl
      · simp only [lengths, verified, and_self, if_true]
        by_cases first : pkg.index = 0 <;>
          by_cases start : pkg.before =
            v.domain.hash (F Publisher.initLabel [v.domain.root, v.domain.app]) <;>
          by_cases far : pkg.index > ordinal v.profile pkg.sig.address <;>
          simp [first, start, far]
    · simp only [lengths]
      rfl

/-- The reader on real bytes. `Reader.inspect` applies rule 1 to the
computed endpoint, so an impossible index is reported as `impossible`. -/
def packageReader (v : Verifier Id) (key : Bytes) (archive : Bool) : Reader.Config where
  scope := ⟨key, v.domain.app, archive⟩
  genesis := Publisher.genesis v.domain
  verify := endpoint v
  checkBridge := checkBridge v.profile v.domain

/-- The reader's inspection and the comparison's inspection give the same
verdict on every record, with the same endpoint. -/
theorem packageReader_inspect (v : Verifier Id) (key : Bytes) (archive : Bool) (r : Record) :
    Reader.inspect (packageReader v key archive) r =
      match inspect v r with
      | .invalid => .error .invalid
      | .impossible => .error .impossible
      | .verified e => .ok ⟨r, e⟩ := by
  rw [inspect_endpoint]
  unfold Reader.inspect judge
  change (match endpoint v r with
    | none => _
    | some e => _) = _
  cases endpoint v r with
  | none => rfl
  | some e =>
    change (if e.k = 0 ∧ e.before ≠ Publisher.genesis v.domain then _ else _) = _
    by_cases first : e.k = 0 ∧ e.before ≠ Publisher.genesis v.domain
    · simp only [if_pos first]
    · by_cases far : e.k > e.ordinal
      · simp only [if_neg first, if_pos far]
      · simp only [if_neg first, if_neg far]

private theorem fits64 {x : Bytes} (h : x.length = 64) : Fits x := by
  unfold Fits
  rw [h]
  decide

private theorem index_fits (k : Nat) : Fits (be 48 k) := by
  unfold Fits
  rw [be_length]
  decide

/-- A computed endpoint is an authenticated one, whatever its index. -/
theorem endpoint_authenticated {S : Scheme} {H : Honest} {v : Verifier Id}
    {R : Reading S v.profile}
    (backs : Backs S H v R) (sized : ∀ x, (v.domain.hash x).length = 64)
    {r : Record} {e : Endpoint} (h : endpoint v r = some e) :
    Authenticated S H v.profile v.domain R r e := by
  simp only [endpoint, bind, pure] at h
  split at h <;> try contradiction
  rename_i pkg decoded
  split at h <;> try contradiction
  rename_i lengths
  split at h <;> try contradiction
  rename_i verified
  obtain ⟨valid, _, _⟩ := Codec.accepted decoded
  obtain ⟨bound, before, layout⟩ := package_valid.mp valid
  obtain ⟨depth, digits⟩ := signature_path layout
  have accepted := backs _ _ _ layout lengths.2.2.1 lengths.2.2.2 verified
  cases h
  refine ⟨pkg, decoded, rfl, rfl, accepted, bound, before, depth, digits, rfl, ⟨?_, ?_⟩, rfl⟩
  · intro x mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h <;> rw [h]
    · exact lengths.2.1
    · exact index_fits _
    · exact fits64 before
  · intro x mem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with h | h | h | h <;> rw [h]
    · exact fits64 lengths.1
    · exact pathEnc_fits (depth ▸ v.profile.high.isLt)
    · exact lengths.2.2.1
    · exact fits64 (sized _)

theorem packageReader_pinned {S : Scheme} {H : Honest} {v : Verifier Id} {R : Reading S v.profile}
    (width : S.b ≤ 256 ^ 4) (backs : Backs S H v R)
    (sized : ∀ x, (v.domain.hash x).length = 64) (key : Bytes) (archive : Bool) :
    Pinned S H v.profile v.domain R (packageReader v key archive) where
  width := width
  hash := sized
  genesis := rfl
  verify := fun _ _ ok => endpoint_authenticated backs sized ok
  bridge := rfl

variable (hashes : Hashes Id) (pin : Pin)

/-- Acceptance by the history verifier is an answer of `V3.verify`, and
the answer is the address written in the signature. -/
theorem verify_address {x doc : Bytes} {sig : Signature}
    (ok : (pin.verifier hashes).verify x doc sig = true) :
    V3.verify hashes pin.publicKey x doc ((signature pin.key.profile).put sig) =
      some sig.address := by
  simp only [Pin.verifier, bind, pure] at ok
  split at ok
  · rename_i address found
    rw [found]
    exact congrArg some (of_decide_eq_true ok)
  · contradiction

/-- A package is its index, its commitment and its signature, in that
order and with nothing else. -/
theorem package_bytes {p : Profile} {bytes : Bytes} {pkg : Package}
    (decoded : (historyPackage p).decode bytes = some pkg) :
    bytes = be 48 pkg.index ++ pkg.before ++ (signature p).put pkg.sig := by
  obtain ⟨_, enc, _⟩ := Codec.accepted decoded
  rw [(Codec.encode_iff.mp enc).2, List.append_assoc]
  rfl

/-- **No second way in.** A record gets an endpoint only if `V3.verify` accepted
the package's own signature bytes, on its exact document, under the
revision 2 context of the index and commitment written in that package.
The endpoint's ordinal is the ordinal of the address that call returned.
A signature that verifies under any other context gives no endpoint. -/
theorem endpoint_verified {r : Record} {e : Endpoint}
    (ok : endpoint (pin.verifier hashes) r = some e) :
    ∃ sig address, r.package = be 48 e.k ++ e.before ++ sig ∧
      V3.verify hashes pin.publicKey (context (pin.domain hashes) e.k e.before) r.document sig =
        some address ∧
      e.ordinal = ordinal pin.key.profile address := by
  simp only [endpoint, bind, pure] at ok
  split at ok <;> try contradiction
  rename_i pkg decoded
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i verified
  cases ok
  exact ⟨_, pkg.sig.address, package_bytes decoded, verify_address hashes pin verified, rfl⟩

/-- The same statement for a verdict of the reader or of a comparison. -/
theorem inspect_verified {r : Record} {e : Endpoint}
    (ok : inspect (pin.verifier hashes) r = .verified e) :
    ∃ sig address, r.package = be 48 e.k ++ e.before ++ sig ∧
      V3.verify hashes pin.publicKey (context (pin.domain hashes) e.k e.before) r.document sig =
        some address ∧
      e.ordinal = ordinal pin.key.profile address := by
  rw [inspect_endpoint] at ok
  cases found : endpoint (pin.verifier hashes) r with
  | none => simp [found, judge] at ok
  | some x =>
    simp only [found, judge] at ok
    (repeat' split at ok) <;> try contradiction
    cases ok
    exact endpoint_verified hashes pin found

end Deterministic

/-! The pinned key of an honest signer. -/

private theorem digest_length (x : Digest64) : (ofArray x.val).length = 64 := by
  apply Eq.trans _ x.property
  simp [ofArray, ByteArray.size]

/-- **The real verifier backs the acceptance contract.** Pin the key bytes
of a signer and take any of its signing traces. Whatever the history
verifier accepts on real bytes, the verifier of spec §5 accepts on the
decoded records under the signer's root identifier and top descriptor. -/
theorem verifier_backs (sha512 : Bytes → Signing.Fixed 64) (mat : Signing.Material)
    (t : Signing.Trace) {pin : Pin}
    (decoded : TrustedKey.decode pin.publicKey = some pin.key)
    (honest : pin.publicKey = Signing.publicKey pin.key.profile mat) :
    Backs (V3.scheme (ofPure sha512 mat.rootHash) pin.key.profile (V3.instanceOf mat))
      (Signing.honest pin.key.profile mat t) (pin.verifier (ofPure sha512 mat.rootHash))
      (Reading.concrete (ofPure sha512 mat.rootHash) pin.key.profile (V3.instanceOf mat)) := by
  intro x doc sig valid _ _ ok
  have verified : V3.verify (ofPure sha512 mat.rootHash) pin.publicKey x doc
      ((signature pin.key.profile).put sig) = some sig.address := verify_address _ pin ok
  obtain ⟨key, sig', N, hk, hs, hN, typed, _⟩ := (V3.verify_iff _).mp verified
  rw [decoded] at hk
  cases hk
  have again : (signature pin.key.profile).decode ((signature pin.key.profile).put sig) =
      some sig := Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨valid, rfl⟩)
  rw [again] at hs
  cases hs
  obtain ⟨_, inst, desc⟩ := V3.pinned_key (honest ▸ decoded)
  have same : N = V3.instanceOf mat := by
    unfold digest? at hN
    split at hN
    · exact (Option.some.inj hN).symm.trans (Subtype.ext (congrArg toArray inst))
    · contradiction
  subst same
  rw [honest, V3.root_eq, desc] at typed
  exact typed

/-- **The executable reader meets the acceptance contract.** For the key
bytes of an honest signer, every statement of `Accepted` that takes a
`Pinned` reader holds for the reader on real bytes: an accepted record
gives the signer's entry into XMSS or a located forgery, and a bridge
gives hashed claims and no signature. -/
theorem pinned (sha512 : Bytes → Signing.Fixed 64) (mat : Signing.Material)
    (t : Signing.Trace) {pin : Pin}
    (decoded : TrustedKey.decode pin.publicKey = some pin.key)
    (honest : pin.publicKey = Signing.publicKey pin.key.profile mat) (archive : Bool) :
    Pinned (V3.scheme (ofPure sha512 mat.rootHash) pin.key.profile (V3.instanceOf mat))
      (Signing.honest pin.key.profile mat t) pin.key.profile
      (pin.domain (ofPure sha512 mat.rootHash))
      (Reading.concrete (ofPure sha512 mat.rootHash) pin.key.profile (V3.instanceOf mat))
      (packageReader (pin.verifier (ofPure sha512 mat.rootHash)) pin.publicKey archive) :=
  packageReader_pinned pin.key.profile.width_le (verifier_backs sha512 mat t decoded honest)
    (fun _ => digest_length _) pin.publicKey archive

end Cylor.History
