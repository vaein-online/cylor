/-
History revision 2, what an accepted history establishes. One reader pins
a v3 key, a history domain and a profile. A verified record yields the
signer's entry into XMSS on its exact document, or a forgery among the
XMSS records of its decoded signature. A skip entry yields a hashed claim
and nothing else. Agreement with the signer's committed claims needs the
publication policy and holds up to a collision between two step frames.
No statement assumes XMSS or the hash secure, and none gives a signature
for a skipped index.
-/
import Cylor.Comparison
import Cylor.Coverage
import Cylor.PublisherTrace
import Cylor.Verify

namespace Cylor.History

open Wire

open Reader (Head Endpoint Record Entry Checkpoint Represents Checked Follows)

/-! One verified record. -/

/-- The claim a reader hashes for a verified record: its verified address
and the digest of its exact document under the signed context. -/
def claimOf (D : Domain) (k : Nat) (c : Bytes) (a : List Nat) (doc : Bytes) : Claim :=
  ⟨pathEnc a, Publisher.digest D k c doc⟩

/-- The endpoint computed from one verified record at address `a`. -/
structure Sealed (p : Profile) (D : Domain) (e : Endpoint) (a : List Nat) (doc : Bytes) :
    Prop where
  index : e.k < 256 ^ 48
  before : e.before.length = 64
  depth : a.length = p.depth
  digits : ∀ i ∈ a, i < p.width
  position : e.ordinal = ordinal p a
  fits : FitsStep D e.k e.before (claimOf D e.k e.before a doc)
  commitment : e.commitment = D.hash (stepInput D e.k e.before (claimOf D e.k e.before a doc))

/-- How a verifier for the scheme `S` sees a decoded XMSS signature. The
map is the only freedom, and it is injective on valid signatures. So a
signature the scheme checks stands for exactly one decoded signature. -/
structure Reading (S : Scheme) (p : Profile) where
  xsig : XmssSignature → S.XSig
  faithful : ∀ a b, (xmssSignature p).valid a → (xmssSignature p).valid b →
    xsig a = xsig b → a = b

/-- A decoded child record as the verifier of spec §5 takes it: its
position, its disclosure, the canonical bytes of its descriptor and its
XMSS signature. -/
def Reading.child {S : Scheme} {p : Profile} (R : Reading S p) (c : Child) : ChildRec S :=
  ⟨c.position, c.disclosure, (descriptor p).put c.next, R.xsig c.sig⟩

/-- A decoded message record as the verifier of spec §5 takes it. -/
def Reading.message {S : Scheme} {p : Profile} (R : Reading S p) (x : Message) : MsgRec S :=
  ⟨x.position, x.disclosure, R.xsig x.sig⟩

/-- The reading of the concrete v3 verifier: an XMSS signature is its
canonical bytes. The records are `Crypto.V3.childRec` and `msgRec`. -/
def Reading.concrete (hashes : Crypto.Hashes Id) (p : Profile) (N : Crypto.Digest64) :
    Reading (Crypto.V3.scheme hashes p N) p where
  xsig := (xmssSignature p).put
  faithful := by
    intro a b va vb same
    have first := Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨va, rfl⟩)
    have second := Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨vb, rfl⟩)
    change (xmssSignature p).put a = (xmssSignature p).put b at same
    rw [same] at first
    exact Option.some.inj (first.symm.trans second)

theorem Reading.concrete_child (hashes : Crypto.Hashes Id) (p : Profile) (N : Crypto.Digest64) :
    (Reading.concrete hashes p N).child = Crypto.V3.childRec hashes p N := rfl

theorem Reading.concrete_message (hashes : Crypto.Hashes Id) (p : Profile)
    (N : Crypto.Digest64) :
    (Reading.concrete hashes p N).message = Crypto.V3.msgRec hashes p N := rfl

/-- The positions of the records read are the address written in the signature. -/
theorem Reading.address {S : Scheme} {p : Profile} (R : Reading S p) (sig : Signature) :
    (sig.children.map R.child).map (·.i) ++ [(R.message sig.message).i] = sig.address := by
  simp [Signature.address, List.map_map, Function.comp_def, Reading.child, Reading.message]

/-- A successful local check of one record. Its package decodes
canonically. The verifier of spec §5 accepts the records of the decoded
signature, on the exact document, under the signer's key and the revision
2 context for the index and predecessor written in the package. The
endpoint uses the address written in that signature. -/
def Authenticated (S : Scheme) (H : Honest) (p : Profile) (D : Domain) (R : Reading S p)
    (r : Record) (e : Endpoint) : Prop :=
  ∃ pkg, (historyPackage p).decode r.package = some pkg ∧
    pkg.index = e.k ∧ pkg.before = e.before ∧
    verifyFrom S H.R (H.desc []) [] (pkg.sig.children.map R.child) (R.message pkg.sig.message)
      (context D e.k e.before) r.document = true ∧
    Sealed p D e pkg.sig.address r.document

/-- **A fresh forgery inside one accepted record.** One of the records of
its decoded signature verifies under a key of a slot the signer opened, on
the input the verifier computed, and that slot never signed this input.
Each record keeps its decoded position and disclosure and the canonical
bytes of its descriptor. The reading only fixes how the scheme sees a
decoded XMSS signature, one to one. This is false whenever every record
carries an input the signer logged in that slot, by `ForgedIn.absent`. -/
def Forged (S : Scheme) (H : Honest) (p : Profile) (D : Domain) (R : Reading S p) (r : Record)
    (e : Endpoint) : Prop :=
  ∃ pkg, (historyPackage p).decode r.package = some pkg ∧
    ForgedIn S H [] (pkg.sig.children.map R.child) (R.message pkg.sig.message)
      (context D e.k e.before) r.document

/-- Some record of the trace holds a forgery. -/
def ForgedAmong (S : Scheme) (H : Honest) (p : Profile) (D : Domain) (R : Reading S p)
    (xs : List Entry) : Prop :=
  ∃ e ∈ xs, Forged S H p D R e.record e.endpoint

theorem Forged.forgery {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {r : Record} {e : Endpoint} : Forged S H p D R r e → XmssForgery S H
  | ⟨_, _, inside⟩ => inside.forgery

theorem ForgedAmong.forgery {S : Scheme} {H : Honest} {p : Profile} {D : Domain}
    {R : Reading S p} {xs : List Entry} : ForgedAmong S H p D R xs → XmssForgery S H
  | ⟨_, _, forged⟩ => forged.forgery

/-- **Scope.** An acceptance contract for one reader, relative to fixed
parameters: the signer's log `H` with its root identifier and top
descriptor, the history domain `D` with its root, application and 64-byte
hash, the profile, the reading of its verifier and the genesis commitment
of revision 2. It does not relate the reader's stored key bytes to `H`,
the scheme's dimensions to the profile, or `D.root` to `H.R`. A deployment
establishes those. -/
structure Pinned (S : Scheme) (H : Honest) (p : Profile) (D : Domain) (R : Reading S p)
    (cfg : Reader.Config) : Prop where
  width : S.b ≤ 256 ^ 4
  hash : ∀ x, (D.hash x).length = 64
  genesis : cfg.genesis = Publisher.genesis D
  verify : ∀ r e, cfg.verify r = some e → Authenticated S H p D R r e
  bridge : cfg.checkBridge = checkBridge p D

/-- **One accepted record.** The signer entered XMSS at the address
written in the decoded signature, on this exact document, under the
context naming this index and predecessor. Otherwise one of the records
of that decoded signature is a forgery. -/
theorem record_entered {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    (width : S.b ≤ 256 ^ 4) {r : Record} {e : Endpoint}
    (ok : Authenticated S H p D R r e) :
    ∃ pkg, (historyPackage p).decode r.package = some pkg ∧
      Sealed p D e pkg.sig.address r.document ∧
      (Entered H pkg.sig.address (context D e.k e.before) r.document ∨ Forged S H p D R r e) := by
  obtain ⟨pkg, decoded, _, _, accepted, sealed⟩ := ok
  refine ⟨pkg, decoded, sealed, ?_⟩
  rcases extract_located S H width _ [] _ _ _ Opened.root accepted with
    ⟨hr, hc, hM, signed⟩ | forged
  · exact .inl ⟨_, _, _, (R.address pkg.sig).symm, hr, hc, hM, by simpa using signed⟩
  · exact .inr ⟨pkg, decoded, forged⟩

/-! The executable inspection meets this contract. -/

/-- The pinned v3 verifier accepts a canonically decoded signature, on a
context and document that can be framed, only if the verifier of spec §5
accepts its decoded records under the signer's key. `Reading.concrete`
is the reading of the concrete scheme. `History.verifier_backs` in
`Packages` proves this for the history verifier on real signature bytes. -/
def Backs (S : Scheme) (H : Honest) (v : Verifier Id) (R : Reading S v.profile) : Prop :=
  ∀ x doc sig, (signature v.profile).valid sig → Fits x → Fits doc →
    v.verify x doc sig = true →
    verifyFrom S H.R (H.desc []) [] (sig.children.map R.child) (R.message sig.message) x doc = true

private theorem fits64 {x : Bytes} (h : x.length = 64) : Fits x := by
  unfold Fits
  rw [h]
  decide

private theorem index_fits (k : Nat) : Fits (be 48 k) := by
  unfold Fits
  rw [be_length]
  decide

private theorem fit3 {a b c : Bytes} (ha : Fits a) (hb : Fits b) (hc : Fits c) :
    FitFields [a, b, c] := by
  intro x mem
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h <;> rw [h] <;> assumption

private theorem fit4 {a b c d : Bytes} (ha : Fits a) (hb : Fits b) (hc : Fits c) (hd : Fits d) :
    FitFields [a, b, c, d] := by
  intro x mem
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h <;> rw [h] <;> assumption

theorem inspect_authenticated {S : Scheme} {H : Honest} {v : Verifier Id}
    {R : Reading S v.profile}
    (backs : Backs S H v R) (sized : ∀ x, (v.domain.hash x).length = 64)
    {r : Record} {e : Endpoint} (h : inspect v r = .verified e) :
    Authenticated S H v.profile v.domain R r e := by
  simp only [inspect, bind, pure, initialHead] at h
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
  have final : Authenticated S H v.profile v.domain R r
      ⟨pkg.index, pkg.before,
        v.domain.hash (stepInput v.domain pkg.index pkg.before
          ⟨pathEnc pkg.sig.address,
            v.domain.hash (documentInput v.domain
              (context v.domain pkg.index pkg.before) r.document)⟩),
        ordinal v.profile pkg.sig.address⟩ :=
    ⟨pkg, decoded, rfl, rfl, accepted, bound, before, depth, digits, rfl,
      ⟨fit3 lengths.2.1 (index_fits _) (fits64 before),
        fit4 (fits64 lengths.1) (pathEnc_fits (depth ▸ v.profile.high.isLt)) lengths.2.2.1
          (fits64 (sized _))⟩, rfl⟩
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact final
  · split at h <;> try contradiction
    cases h
    exact final

/-- The reader built from the executable inspection and bridge check. -/
def reader (v : Verifier Id) (key : Bytes) (archive : Bool) : Reader.Config where
  scope := ⟨key, v.domain.app, archive⟩
  genesis := Publisher.genesis v.domain
  verify r :=
    match inspect v r with
    | .verified e => some e
    | _ => none
  checkBridge := checkBridge v.profile v.domain

theorem reader_pinned {S : Scheme} {H : Honest} {v : Verifier Id} {R : Reading S v.profile}
    (width : S.b ≤ 256 ^ 4) (backs : Backs S H v R)
    (sized : ∀ x, (v.domain.hash x).length = 64) (key : Bytes) (archive : Bool) :
    Pinned S H v.profile v.domain R (reader v key archive) where
  width := width
  hash := sized
  genesis := rfl
  verify := by
    intro r e ok
    simp only [reader] at ok
    split at ok <;> try contradiction
    rename_i found eq
    cases ok
    exact inspect_authenticated backs sized eq
  bridge := rfl

/-! A bridge. -/

/-- A verified bridge is a canonical list of skip entries that reproduces
the signed predecessor in strict physical order. -/
theorem checkBridge_verified {p : Profile} {D : Domain} {h : Head} {e : Endpoint}
    {bytes : Bytes} (ok : checkBridge p D h e bytes = .verified) :
    ∃ skips, ((skipEntry p).many (e.k - h.count)).encode skips = some bytes ∧
      run D h.count h.commitment (skips.map claim) = e.before ∧
      Ordered p h.nextOrdinal e.ordinal skips := by
  have native : checkBridge p D h e (ofArray (toArray bytes)) = .verified := by
    rw [array_roundtrip]
    exact ok
  rw [checkBridge_eq] at native
  cases found : scan p D h (e.k - h.count) (toArray bytes) with
  | none =>
    rw [found] at native
    contradiction
  | some s =>
    rw [found] at native
    obtain ⟨skips, enc, _, eq, ord⟩ := scan_run p D h _ _ s found e.ordinal
    rw [array_roundtrip] at enc
    simp only [classify] at native
    split at native <;> try contradiction
    rename_i equal
    split at native <;> try contradiction
    rename_i ordered
    exact ⟨skips, enc, eq ▸ Decidable.of_not_not equal, ord.mp ordered⟩

private theorem skip_fits {p : Profile} {x : SkipEntry} (valid : (skipEntry p).valid x) :
    Fits (claim x).address ∧ Fits (claim x).digest := by
  obtain ⟨⟨depth, _⟩, digest⟩ := skip_valid.mp valid
  exact ⟨pathEnc_fits (depth ▸ p.high.isLt), fits64 digest⟩

/-- **One step across a bridge.** The arriving record is one accepted
record. Some canonical list of skip entries opens its signed predecessor
from the reader's head with ordered claims. The conclusion names no entry
into XMSS for any skipped index. -/
theorem bridged_step {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) {c : Checkpoint} {e : Entry}
    (checked : Checked cfg e) (next : Follows cfg c .bridged e) :
    ∃ skips bytes,
      ((skipEntry p).many (e.endpoint.k - (Reader.head cfg c).count)).encode skips = some bytes ∧
      run D (Reader.head cfg c).count (Reader.head cfg c).commitment (skips.map claim) =
        e.endpoint.before ∧
      Ordered p (Reader.head cfg c).nextOrdinal e.endpoint.ordinal skips ∧
      ∃ pkg, (historyPackage p).decode e.record.package = some pkg ∧
        Sealed p D e.endpoint pkg.sig.address e.record.document ∧
        (Entered H pkg.sig.address (context D e.endpoint.k e.endpoint.before) e.record.document ∨
          Forged S H p D R e.record e.endpoint) := by
  obtain ⟨_, _, bytes, ok⟩ := next
  rw [pinned.bridge] at ok
  obtain ⟨skips, enc, opened, order⟩ := checkBridge_verified ok
  exact ⟨skips, bytes, enc, opened, order,
    record_entered pinned.width (pinned.verify _ _ (Reader.inspect_ok checked).2.1)⟩

/-! Openings of an accepted history. -/

/-- **A journal**, from index `k` and commitment `c`. `xs` holds verified
records, newest first. `claims` holds one claim for each index, oldest
first. A record adds its claim together with the signer's entry into XMSS
on its exact document. A skip adds a claim and nothing else.

This is an opening of a commitment and no more. It does not say that the
records passed the reader's checks, and a skip is constrained only by the
lengths its frame needs. `Represents` supplies the first. A checked bridge
supplies canonical form and order (`checkBridge_verified`). -/
inductive Journal (H : Honest) (p : Profile) (D : Domain) (k : Nat) (c : Bytes) :
    List Entry → List Claim → Prop where
  | start : Journal H p D k c [] []
  | record {xs claims e a} (prior : Journal H p D k c xs claims)
      (index : e.endpoint.k = k + claims.length)
      (before : e.endpoint.before = run D k c claims)
      (sealed : Sealed p D e.endpoint a e.record.document)
      (entered : Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document) :
      Journal H p D k c (e :: xs)
        (claims ++ [claimOf D e.endpoint.k e.endpoint.before a e.record.document])
  | skip {xs claims} (prior : Journal H p D k c xs claims) (x : Claim)
      (fits : Fits x.address ∧ Fits x.digest) : Journal H p D k c xs (claims ++ [x])

theorem Journal.skips {H : Honest} {p : Profile} {D : Domain} {k : Nat} {c : Bytes}
    {xs : List Entry} {claims : List Claim} (j : Journal H p D k c xs claims)
    (more : List Claim) (fits : ∀ x ∈ more, Fits x.address ∧ Fits x.digest) :
    Journal H p D k c xs (claims ++ more) := by
  induction more generalizing claims with
  | nil => simpa using j
  | cons x more ih =>
    have := ih (j.skip x (fits x (by simp))) (fun y mem => fits y (by simp [mem]))
    simpa [List.append_assoc] using this

/-- Each claim has at most one record: a skip adds a claim alone. -/
theorem Journal.records_le {H : Honest} {p : Profile} {D : Domain} {k : Nat} {c : Bytes}
    {xs : List Entry} {claims : List Claim} (j : Journal H p D k c xs claims) :
    xs.length ≤ claims.length := by
  induction j with
  | start => exact Nat.le_refl _
  | record _ _ _ _ _ ih => simpa using ih
  | skip _ _ _ ih => simp only [List.length_append, List.length_singleton]; omega

/-- **Where a signature stands.** Each verified record sits at its own
index, after exactly the claims below it. Its document entered XMSS at
the address in its claim. -/
theorem Journal.place {H : Honest} {p : Profile} {D : Domain} {k : Nat} {c : Bytes}
    {xs : List Entry} {claims : List Claim} (j : Journal H p D k c xs claims) :
    ∀ e ∈ xs, ∃ a, Sealed p D e.endpoint a e.record.document ∧
      Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document ∧
      k ≤ e.endpoint.k ∧ e.endpoint.k - k < claims.length ∧
      claims[e.endpoint.k - k]? =
        some (claimOf D e.endpoint.k e.endpoint.before a e.record.document) ∧
      e.endpoint.before = run D k c (claims.take (e.endpoint.k - k)) := by
  induction j with
  | start => simp
  | @record xs claims e a prior index before sealed entered ih =>
    intro other mem
    rcases List.mem_cons.mp mem with rfl | old
    · have at_end : other.endpoint.k - k = claims.length := by omega
      refine ⟨a, sealed, entered, by omega, by simp [at_end], ?_, ?_⟩
      · rw [at_end, List.getElem?_concat_length]
      · rw [at_end, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact before
    · obtain ⟨b, s, en, ge, lt, found, pre⟩ := ih other old
      refine ⟨b, s, en, ge, by simp; omega, ?_, ?_⟩
      · rw [List.getElem?_append_left lt]
        exact found
      · rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
        exact pre
  | @skip xs claims prior x fits ih =>
    intro other mem
    obtain ⟨b, s, en, ge, lt, found, pre⟩ := ih other mem
    refine ⟨b, s, en, ge, by simp; omega, ?_, ?_⟩
    · rw [List.getElem?_append_left lt]
      exact found
    · rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
      exact pre

/-- Length facts every step frame needs. One verified record supplies them. -/
structure Roomy (D : Domain) : Prop where
  root : Fits D.root
  app : Fits D.app
  context : ∀ k c, c.length = 64 → Fits (context D k c)

theorem Sealed.roomy {p : Profile} {D : Domain} {e : Endpoint} {a : List Nat} {doc : Bytes}
    (s : Sealed p D e a doc) : Roomy D where
  root := s.fits.2 _ (by simp)
  app := s.fits.1 _ (by simp)
  context := by
    intro k c len
    have fit : Fits (History.context D e.k e.before) := s.fits.2 _ (by simp)
    unfold Fits at *
    rw [context_length D k e.k (len.trans s.before.symm)]
    exact fit

private theorem run_sized {D : Domain} (sized : ∀ x, (D.hash x).length = 64) {k : Nat}
    {c : Bytes} (len : c.length = 64) (xs : List Claim) : (run D k c xs).length = 64 := by
  induction xs generalizing k c with
  | nil => exact len
  | cons a xs ih => exact ih (sized _)

/-- Every frame of a journal is canonically framed. -/
theorem Journal.fits {H : Honest} {p : Profile} {D : Domain} {k : Nat} {c : Bytes}
    {xs : List Entry} {claims : List Claim} (sized : ∀ x, (D.hash x).length = 64)
    (roomy : Roomy D) (len : c.length = 64) (j : Journal H p D k c xs claims) :
    fitsRun D k c claims := by
  induction j with
  | start => trivial
  | record prior index before sealed _ ih =>
    rw [fitsRun_append]
    refine ⟨ih, ?_, trivial⟩
    rw [← index, ← before]
    exact sealed.fits
  | @skip xs claims prior x fits ih =>
    rw [fitsRun_append]
    have size := run_sized (k := k) sized len claims
    exact ⟨ih, ⟨fit3 roomy.app (index_fits _) (fits64 size),
      fit4 roomy.root fits.1 (roomy.context _ _ size) fits.2⟩, trivial⟩

/-- **An opening of one checkpoint**: a journal that reaches its head and
starts at genesis, or at the signed predecessor of an adopted record.
Below an adopted start it holds no claim at all. The claims are whatever
the caller supplies. `hashed_journal` shows that the claims a reader
actually hashed form one. -/
structure Opens (H : Honest) (p : Profile) (D : Domain) (cfg : Reader.Config)
    (c : Checkpoint) (xs : List Entry) (start : Nat) (origin : Bytes) (claims : List Claim) :
    Prop where
  journal : Journal H p D start origin xs claims
  count : start + claims.length = (Reader.head cfg c).count
  commitment : run D start origin claims = (Reader.head cfg c).commitment
  sized : origin.length = 64
  fresh : c.adoptedAt = none → start = 0 ∧ origin = Publisher.genesis D
  adopted : ∀ k, c.adoptedAt = some k →
    start = k ∧ ∃ e ∈ xs, e.endpoint.k = k ∧ e.endpoint.before = origin

private theorem extend {H : Honest} {p : Profile} {D : Domain} {start : Nat} {origin : Bytes}
    {xs : List Entry} {claims : List Claim} {e : Entry} {a : List Nat}
    (j : Journal H p D start origin xs claims) (mid : List Claim)
    (fits : ∀ x ∈ mid, Fits x.address ∧ Fits x.digest)
    (index : e.endpoint.k = start + (claims ++ mid).length)
    (before : e.endpoint.before = run D start origin (claims ++ mid))
    (sealed : Sealed p D e.endpoint a e.record.document)
    (entered : Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document) :
    Journal H p D start origin (e :: xs)
        (claims ++ mid ++ [claimOf D e.endpoint.k e.endpoint.before a e.record.document]) ∧
      start + (claims ++ mid ++
        [claimOf D e.endpoint.k e.endpoint.before a e.record.document]).length =
        e.endpoint.after.count ∧
      run D start origin (claims ++ mid ++
        [claimOf D e.endpoint.k e.endpoint.before a e.record.document]) =
        e.endpoint.after.commitment := by
  refine ⟨(j.skips mid fits).record index before sealed entered, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, Endpoint.after] at index ⊢
    omega
  · rw [run_append, ← index, ← before]
    exact sealed.commitment.symm

private theorem fresh_trace {cfg : Reader.Config} {c : Checkpoint} {xs : List Entry}
    (h : Represents cfg c xs) (zero : (Reader.head cfg c).count = 0) : xs = [] := by
  cases h with
  | empty => rfl
  | push _ _ _ =>
    rw [Reader.advance_head] at zero
    simp [Endpoint.after] at zero

/-- A linked record extends an opening by its own claim. -/
theorem Opens.linked {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims : List Claim}
    {e : Entry} {a : List Nat} (opens : Opens H p D cfg c xs start origin claims)
    (next : Follows cfg c .linked e) (sealed : Sealed p D e.endpoint a e.record.document)
    (entered : Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document) :
    Opens H p D cfg (Reader.advance cfg c .linked e) (e :: xs) start origin
      (claims ++ [claimOf D e.endpoint.k e.endpoint.before a e.record.document]) := by
  obtain ⟨index, before, _⟩ := next
  obtain ⟨j, count, commitment⟩ := extend opens.journal [] (by simp)
    (by rw [List.append_nil]; exact index.trans opens.count.symm)
    (by rw [List.append_nil]; exact before.trans opens.commitment.symm) sealed entered
  rw [List.append_nil] at j count commitment
  refine ⟨j, ?_, ?_, opens.sized, opens.fresh, fun k eq => ?_⟩
  · rw [Reader.advance_head]; exact count
  · rw [Reader.advance_head]; exact commitment
  · obtain ⟨at_k, old, mem, rest⟩ := opens.adopted k eq
    exact ⟨at_k, old, List.mem_cons_of_mem _ mem, rest⟩

/-- A bridged record extends an opening by the claims of the given skip
entries and then its own. The skip entries must be valid, fill the gap
and hash from the head to the record's signed predecessor. -/
theorem Opens.bridged {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims : List Claim}
    {e : Entry} {a : List Nat} {skips : List SkipEntry}
    (opens : Opens H p D cfg c xs start origin claims)
    (later : (Reader.head cfg c).count < e.endpoint.k)
    (valid : ∀ y ∈ skips, (skipEntry p).valid y)
    (size : skips.length = e.endpoint.k - (Reader.head cfg c).count)
    (opened : run D (Reader.head cfg c).count (Reader.head cfg c).commitment (skips.map claim) =
      e.endpoint.before)
    (sealed : Sealed p D e.endpoint a e.record.document)
    (entered : Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document) :
    Opens H p D cfg (Reader.advance cfg c .bridged e) (e :: xs) start origin
      (claims ++ skips.map claim ++
        [claimOf D e.endpoint.k e.endpoint.before a e.record.document]) := by
  obtain ⟨j, count, commitment⟩ := extend opens.journal (skips.map claim)
    (by
      intro x mem
      obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
      exact skip_fits (valid y inside))
    (by
      have := opens.count
      simp only [List.length_append, List.length_map, size]
      omega)
    (by rw [run_append, opens.count, opens.commitment]; exact opened.symm) sealed entered
  refine ⟨j, ?_, ?_, opens.sized, opens.fresh, fun k eq => ?_⟩
  · rw [Reader.advance_head]; exact count
  · rw [Reader.advance_head]; exact commitment
  · obtain ⟨at_k, old, mem, rest⟩ := opens.adopted k eq
    exact ⟨at_k, old, List.mem_cons_of_mem _ mem, rest⟩

/-- An adopted record starts an opening at its own index, from its signed
predecessor, with its own claim alone. -/
theorem Opens.adopt {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {e : Entry} {a : List Nat}
    (sealed : Sealed p D e.endpoint a e.record.document)
    (entered : Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document) :
    Opens H p D cfg (Reader.advance cfg c .adopted e) [e] e.endpoint.k e.endpoint.before
      [claimOf D e.endpoint.k e.endpoint.before a e.record.document] := by
  refine ⟨Journal.record .start rfl rfl sealed entered, ?_, ?_, sealed.before,
    fun eq => ?_, fun k eq => ?_⟩
  · rw [Reader.advance_head]; rfl
  · rw [Reader.advance_head]; exact sealed.commitment.symm
  · simp [Reader.advance] at eq
  · simp only [Reader.advance, Option.some.injEq] at eq
    exact ⟨eq, e, by simp, eq, rfl⟩

/-- **Every accepted checkpoint has an opening**, or one of its own records
holds a forgery. This existence form does not say which bridge bytes the
reader was given. `hashed_journal` does. -/
theorem journal {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) {c : Checkpoint}
    {xs : List Entry} (h : Represents cfg c xs) :
    ForgedAmong S H p D R xs ∨
      ∃ start origin claims, Opens H p D cfg c xs start origin claims := by
  induction h with
  | empty =>
    refine .inr ⟨0, Publisher.genesis D, [], .start, rfl, pinned.genesis.symm, pinned.hash _,
      fun _ => ⟨rfl, rfl⟩, fun k eq => ?_⟩
    simp [Reader.initial] at eq
  | @push c xs kind e prior checked next ih =>
    rcases ih with ⟨old, mem, forged⟩ | ⟨start, origin, claims, opens⟩
    · exact .inl ⟨old, List.mem_cons_of_mem _ mem, forged⟩
    obtain ⟨pkg, _, sealed, entered | forged⟩ :=
      record_entered pinned.width (pinned.verify _ _ (Reader.inspect_ok checked).2.1)
    case inr => exact .inl ⟨e, List.mem_cons_self _ _, forged⟩
    right
    cases kind with
    | linked => exact ⟨_, _, _, opens.linked next sealed entered⟩
    | bridged =>
      obtain ⟨later, _, bytes, ok⟩ := next
      rw [pinned.bridge] at ok
      obtain ⟨skips, enc, opened, _⟩ := checkBridge_verified ok
      obtain ⟨⟨size, valid⟩, _⟩ := Codec.encode_iff.mp enc
      exact ⟨_, _, _, opens.bridged later valid size opened sealed entered⟩
    | adopted =>
      obtain rfl := fresh_trace prior next.1
      exact ⟨_, _, _, Opens.adopt sealed entered⟩

/-- A complete checkpoint was never adopted, and an opening of it has one
verified record for every claim. -/
theorem Opens.complete {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims : List Claim}
    (opens : Opens H p D cfg c xs start origin claims) (h : Represents cfg c xs)
    (full : Reader.complete cfg c) :
    start = 0 ∧ origin = Publisher.genesis D ∧ claims.length = xs.length := by
  have never : c.adoptedAt = none := by
    cases adopt : c.adoptedAt with
    | none => rfl
    | some k =>
      have passed := h.bounded.origin k adopt
      simp [Reader.complete, Reader.verifiedPrefix, adopt] at full
      omega
  obtain ⟨rfl, rfl⟩ := opens.fresh never
  have indices := congrArg List.length (h.complete_iff.mp full)
  simp only [List.length_map, List.length_reverse, List.length_range] at indices
  have := opens.count
  exact ⟨rfl, rfl, by omega⟩

/-- **A fully checked prefix.** A complete checkpoint has an opening from
genesis with one verified record for each claim. Every document from index
zero entered XMSS, each under the context naming its index and the
commitment of all documents before it. The order is that of the indices.
The signer's log carries no time. No collision assumption and no
publication policy is used. -/
theorem checked_prefix {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) {c : Checkpoint}
    {xs : List Entry} (h : Represents cfg c xs) (full : Reader.complete cfg c) :
    ForgedAmong S H p D R xs ∨ ∃ claims,
      Opens H p D cfg c xs 0 (Publisher.genesis D) claims ∧ claims.length = xs.length := by
  rcases journal pinned h with forged | ⟨start, origin, claims, opens⟩
  · exact .inl forged
  · obtain ⟨rfl, rfl, size⟩ := opens.complete h full
    exact .inr ⟨claims, opens, size⟩

/-- **Signatures follow coverage.** At a covered index an opening has a
verified record of this reader's trace, placed at that index, whose exact
document entered XMSS. At every other index the trace has no record. -/
theorem Opens.covered {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims : List Claim}
    (opens : Opens H p D cfg c xs start origin claims) (h : Represents cfg c xs) (i : Nat) :
    (Reader.Covered cfg c i → ∃ e ∈ xs, ∃ a, e.endpoint.k = i ∧
      Sealed p D e.endpoint a e.record.document ∧
      Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document ∧
      claims[i - start]? =
        some (claimOf D e.endpoint.k e.endpoint.before a e.record.document)) ∧
    (¬ Reader.Covered cfg c i → ∀ e ∈ xs, e.endpoint.k ≠ i) := by
  refine ⟨fun covered => ?_, fun missing e mem eq => missing ((h.coverage i).mpr ⟨e, mem, eq⟩)⟩
  obtain ⟨e, mem, rfl⟩ := (h.coverage i).mp covered
  obtain ⟨a, sealed, entered, _, _, found, _⟩ := opens.journal.place e mem
  exact ⟨e, mem, a, rfl, sealed, entered, found⟩

/-- **A prefix checked with bridges.** A checkpoint that was never adopted
has an opening from genesis with one claim for every index below its head
and at most that many verified records. `Opens.covered` says which
indices have a record in this reader's trace. For a skipped index the
opening holds a claim and no signing conclusion. -/
theorem bridged_prefix {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) {c : Checkpoint}
    {xs : List Entry} (h : Represents cfg c xs) (never : c.adoptedAt = none) :
    ForgedAmong S H p D R xs ∨ ∃ claims,
      Opens H p D cfg c xs 0 (Publisher.genesis D) claims ∧
      claims.length = (Reader.head cfg c).count ∧ xs.length ≤ claims.length := by
  rcases journal pinned h with forged | ⟨start, origin, claims, opens⟩
  · exact .inl forged
  · obtain ⟨rfl, rfl⟩ := opens.fresh never
    exact .inr ⟨claims, opens, by have := opens.count; omega, opens.journal.records_le⟩

/-- **Openings of one checkpoint agree up to a collision.** Take two
openings of one accepted checkpoint, possibly over different traces. They
start at the same index. They have the same origin and the same claims, or
two of their step frames collide. Nothing follows about the record bytes
or the bridge bytes behind them. -/
theorem Opens.unique {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs xs' : List Entry} {start start' : Nat} {origin origin' : Bytes}
    {claims claims' : List Claim} (sized : ∀ x, (D.hash x).length = 64)
    (h : Represents cfg c xs)
    (one : Opens H p D cfg c xs start origin claims)
    (two : Opens H p D cfg c xs' start' origin' claims') :
    start = start' ∧
      ((origin = origin' ∧ claims = claims') ∨
        ∃ l ∈ frames D start origin claims,
          ∃ r ∈ frames D start origin' claims', Collision D l r) := by
  have same : start = start' := by
    cases adopt : c.adoptedAt with
    | none => rw [(one.fresh adopt).1, (two.fresh adopt).1]
    | some k => rw [(one.adopted k adopt).1, (two.adopted k adopt).1]
  subst same
  refine ⟨rfl, ?_⟩
  have len : claims.length = claims'.length := by
    have := one.count
    have := two.count
    omega
  have ends := one.commitment.trans two.commitment.symm
  cases xs with
  | nil =>
    have zero : (Reader.head cfg c).count = 0 := by
      cases h
      rfl
    have first : claims = [] := List.eq_nil_of_length_eq_zero (by have := one.count; omega)
    have second : claims' = [] := List.eq_nil_of_length_eq_zero (by rw [← len, first]; rfl)
    subst first second
    exact history_binding D start origin origin' [] [] rfl trivial trivial ends
  | cons e rest =>
    obtain ⟨_, sealed, _⟩ := one.journal.place e (List.mem_cons_self _ _)
    exact history_binding D start origin origin' claims claims' len
      (one.journal.fits sized sealed.roomy one.sized)
      (two.journal.fits sized sealed.roomy two.sized) ends

/-! The claims a reader actually hashed. -/

/-- The claim the reader hashes for one accepted record: the address
written in its decoded signature and the digest of its exact document. -/
def recordClaim (p : Profile) (D : Domain) (e : Entry) : Claim :=
  match (historyPackage p).decode e.record.package with
  | some pkg => claimOf D e.endpoint.k e.endpoint.before pkg.sig.address e.record.document
  | none => ⟨[], []⟩

/-- The claims of the skip entries in the bridge bytes the reader was given. -/
def bridgeClaims (p : Profile) (gap : Nat) (bytes : Bytes) : List Claim :=
  match ((skipEntry p).many gap).decode bytes with
  | some skips => skips.map claim
  | none => []

/-- Proof only. How one decision extends the claims the reader has hashed
since its start. Adoption starts again at the adopted record. -/
def grow (p : Profile) (D : Domain) (cfg : Reader.Config) (c : Checkpoint)
    (claims : List Claim) (opts : Reader.Options) : Reader.Decision → List Claim
  | .accept .linked e => claims ++ [recordClaim p D e]
  | .accept .bridged e =>
    claims ++ bridgeClaims p (e.endpoint.k - (Reader.head cfg c).count) (opts.bridge.getD []) ++
      [recordClaim p D e]
  | .accept .adopted e => [recordClaim p D e]
  | _ => claims

/-- Proof only. The claims the reader hashed over a stream of inputs, read
from the records and the bridge bytes it was actually given. -/
def hashed (p : Profile) (D : Domain) (cfg : Reader.Config) :
    Checkpoint → List Claim → List Reader.Input → List Claim
  | _, claims, [] => claims
  | c, claims, x :: tail =>
    hashed p D cfg (Reader.receive cfg c x.1 x.2).1
      (grow p D cfg c claims x.2 (Reader.receive cfg c x.1 x.2).2) tail

private theorem not_contradiction {c : Checkpoint} {e : Entry} {b : Option Bytes}
    {kind : Reader.Advance} {a : Entry} :
    Reader.contradiction c e b ≠ .accept kind a := by
  unfold Reader.contradiction
  split <;> intro h <;> cases h

/-- A bridged acceptance checked the very bytes the caller supplied. -/
theorem bridged_bytes {cfg : Reader.Config} {c : Checkpoint} {r : Record}
    {opts : Reader.Options} {e : Entry} (h : Reader.assess cfg c r opts = .accept .bridged e) :
    ∃ bytes, opts.bridge = some bytes ∧
      cfg.checkBridge (Reader.head cfg c) e.endpoint bytes = .verified := by
  unfold Reader.assess at h
  split at h
  · cases h
  rename_i a _
  have inner : Reader.propose cfg c a opts = .accept .bridged e := by
    cases proposed : Reader.propose cfg c a opts with
    | accept kind x =>
      rw [proposed] at h
      simp only [Reader.requireFull] at h
      split at h
      · cases h
      · exact h
    | reject _ => rw [proposed] at h; cases h
    | conflict _ => rw [proposed] at h; cases h
  unfold Reader.propose at inner
  split at inner
  · split at inner <;> cases inner
  split at inner
  · unfold Reader.compareOld at inner
    split at inner
    · cases inner
    · split at inner <;> cases inner
  simp only [Reader.forward] at inner
  split at inner
  · cases inner
  split at inner
  · exact absurd inner not_contradiction
  split at inner
  · split at inner
    · exact absurd inner not_contradiction
    · split at inner <;> cases inner
  split at inner
  · cases inner
  rename_i bytes given
  split at inner
  · cases inner
  · cases inner
  · exact absurd inner not_contradiction
  · rename_i ok
    cases inner
    exact ⟨bytes, given, ok⟩

private theorem recordClaim_eq {p : Profile} {D : Domain} {e : Entry} {pkg : Package}
    (decoded : (historyPackage p).decode e.record.package = some pkg) :
    recordClaim p D e =
      claimOf D e.endpoint.k e.endpoint.before pkg.sig.address e.record.document := by
  simp only [recordClaim, decoded]

/-- One input extends the opening of the hashed claims. -/
private theorem grow_opens {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) {c : Checkpoint} {xs : List Entry}
    {claims : List Claim} (h : Represents cfg c xs)
    (inv : ForgedAmong S H p D R xs ∨
      ∃ start origin, Opens H p D cfg c xs start origin claims)
    (r : Record) (opts : Reader.Options) :
    ForgedAmong S H p D R (Reader.traceStep xs (Reader.receive cfg c r opts).2) ∨
      ∃ start origin, Opens H p D cfg (Reader.receive cfg c r opts).1
        (Reader.traceStep xs (Reader.receive cfg c r opts).2) start origin
        (grow p D cfg c claims opts (Reader.receive cfg c r opts).2) := by
  simp only [Reader.receive]
  cases eq : Reader.assess cfg c r opts with
  | reject _ => exact inv
  | conflict _ => exact inv
  | accept kind e =>
    obtain ⟨_, checked, next, _, _⟩ := Reader.accepted eq
    simp only [Reader.update, Reader.traceStep]
    rcases inv with ⟨old, mem, forged⟩ | ⟨start, origin, opens⟩
    · exact .inl ⟨old, List.mem_cons_of_mem _ mem, forged⟩
    obtain ⟨pkg, decoded, sealed, entered | forged⟩ :=
      record_entered pinned.width (pinned.verify _ _ (Reader.inspect_ok checked).2.1)
    case inr => exact .inl ⟨e, List.mem_cons_self _ _, forged⟩
    right
    cases kind with
    | linked =>
      simp only [grow, recordClaim_eq decoded]
      exact ⟨_, _, opens.linked next sealed entered⟩
    | bridged =>
      obtain ⟨bytes, given, ok⟩ := bridged_bytes eq
      rw [pinned.bridge] at ok
      obtain ⟨skips, enc, opened, _⟩ := checkBridge_verified ok
      obtain ⟨⟨size, valid⟩, _⟩ := Codec.encode_iff.mp enc
      have read : bridgeClaims p (e.endpoint.k - (Reader.head cfg c).count)
          (opts.bridge.getD []) = skips.map claim := by
        simp only [bridgeClaims, given, Option.getD_some, Codec.decode_iff.mpr enc]
      simp only [grow, recordClaim_eq decoded, read]
      exact ⟨_, _, opens.bridged next.1 valid size opened sealed entered⟩
    | adopted =>
      obtain rfl := fresh_trace h next.1
      simp only [grow, recordClaim_eq decoded]
      exact ⟨_, _, Opens.adopt sealed entered⟩

private theorem hashed_run {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) (inputs : List Reader.Input) :
    ∀ {c : Checkpoint} {xs : List Entry} {claims : List Claim}, Represents cfg c xs →
      (ForgedAmong S H p D R xs ∨ ∃ start origin, Opens H p D cfg c xs start origin claims) →
      ForgedAmong S H p D R (Reader.trace cfg c xs inputs) ∨
        ∃ start origin, Opens H p D cfg (Reader.run cfg c inputs) (Reader.trace cfg c xs inputs)
          start origin (hashed p D cfg c claims inputs) := by
  induction inputs with
  | nil => exact fun _ inv => inv
  | cons x tail ih =>
    intro c xs claims h inv
    exact ih (Reader.step_represents h x.1 x.2) (grow_opens pinned h inv x.1 x.2)

/-- **The claims a reader hashed form an opening.** Run the reader from its
initial checkpoint over any inputs, refusals included. The claims it read
from the accepted records and from the bridge bytes it was given open its
final checkpoint, unless one of its accepted records holds a forgery. -/
theorem hashed_journal {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} (pinned : Pinned S H p D R cfg) (inputs : List Reader.Input) :
    ForgedAmong S H p D R (Reader.trace cfg Reader.initial [] inputs) ∨
      ∃ start origin, Opens H p D cfg (Reader.run cfg Reader.initial inputs)
        (Reader.trace cfg Reader.initial [] inputs) start origin
        (hashed p D cfg Reader.initial [] inputs) :=
  hashed_run pinned inputs .empty
    (.inr ⟨0, Publisher.genesis D, .start, rfl, pinned.genesis.symm, pinned.hash _,
      fun _ => ⟨rfl, rfl⟩, fun k eq => by simp [Reader.initial] at eq⟩)

/-! Agreement with the signer's committed claims. -/

/-- A step frame of the opening and a step frame of the ledger's run from
genesis are distinct and have equal hashes. -/
def Collides (D : Domain) (start : Nat) (origin : Bytes) (claims ledger : List Claim) : Prop :=
  ∃ l ∈ frames D start origin claims,
    ∃ r ∈ frames D 0 (Publisher.genesis D) ledger, Collision D l r

/-- Each verified record was signed over the ledger's commitment at its
own index, which is at most the next free one. So the ledger holds a claim
for every earlier index. This compares commitments and uses no collision
assumption. -/
def Anchored (D : Domain) (xs : List Entry) (ledger : List Claim) : Prop :=
  ∀ e ∈ xs, e.endpoint.k ≤ ledger.length ∧
    e.endpoint.before = run D 0 (Publisher.genesis D) (ledger.take e.endpoint.k)

/-- Below each verified record, the claims of the opening are the ledger's
claims at the same indices. The claim of the newest record is not compared. -/
def Agrees (start : Nat) (xs : List Entry) (claims ledger : List Claim) : Prop :=
  ∀ e ∈ xs, claims.take (e.endpoint.k - start) = (ledger.take e.endpoint.k).drop start

/-- **The policy alone.** Every verified record of an opening was signed
over the ledger's commitment at its index. An adopted start is therefore
a commitment of the ledger. -/
theorem Opens.anchored {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims ledger : List Claim}
    (opens : Opens H p D cfg c xs start origin claims) (policy : OnChain H D ledger) :
    Anchored D xs ledger ∧ origin = run D 0 (Publisher.genesis D) (ledger.take start) := by
  have each : Anchored D xs ledger := by
    intro e mem
    obtain ⟨a, sealed, entered, _⟩ := opens.journal.place e mem
    exact policy a _ _ _ entered sealed.index
  refine ⟨each, ?_⟩
  cases adopt : c.adoptedAt with
  | none =>
    obtain ⟨rfl, rfl⟩ := opens.fresh adopt
    rfl
  | some k =>
    obtain ⟨rfl, first, inside, index, predecessor⟩ := opens.adopted k adopt
    have := (each first inside).2
    rwa [index, predecessor] at this

/-- **Any opening against the signer's ledger.** Assume the publication
policy for a canonically framed ledger. Every verified record was signed
over the ledger's commitment at its index. Below each verified record the
opening's claims are the ledger's, for claims taken from records and from
skip entries alike, unless a step frame of this opening collides with a
step frame of the ledger. The alternatives are not exclusive. -/
theorem Opens.on_ledger {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims ledger : List Claim}
    (sized : ∀ x, (D.hash x).length = 64)
    (opens : Opens H p D cfg c xs start origin claims) (policy : OnChain H D ledger)
    (ledgerFits : fitsRun D 0 (Publisher.genesis D) ledger) :
    Anchored D xs ledger ∧
      (Collides D start origin claims ledger ∨ Agrees start xs claims ledger) := by
  obtain ⟨each, anchor⟩ := opens.anchored policy
  refine ⟨each, ?_⟩
  by_cases hit : Collides D start origin claims ledger
  · exact .inl hit
  right
  intro e mem
  obtain ⟨a, sealed, entered, ge, lt, _, before⟩ := opens.journal.place e mem
  have fits := fitsRun_take (opens.journal.fits sized sealed.roomy opens.sized)
    (e.endpoint.k - start)
  obtain ⟨_, same | ⟨l, mine, r, theirs, bad⟩⟩ := History.anchored policy ledgerFits anchor fits
    (by rw [List.length_take]; omega) before.symm entered sealed.index
  · exact same
  · exact absurd ⟨l, frames_take mine, r, theirs, bad⟩ hit

/-- **The hashed claims against the signer's ledger.** Run the reader over
any inputs and assume the publication policy for a canonically framed
ledger. Unless an accepted record holds a forgery, every verified record
was signed over the ledger's commitment at its index. Below each verified
record the claims the reader hashed are the ledger's, unless a step frame
the reader hashed collides with a step frame of the ledger. -/
theorem hashed_on_ledger {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} {ledger : List Claim} (pinned : Pinned S H p D R cfg)
    (policy : OnChain H D ledger) (ledgerFits : fitsRun D 0 (Publisher.genesis D) ledger)
    (inputs : List Reader.Input) :
    ForgedAmong S H p D R (Reader.trace cfg Reader.initial [] inputs) ∨
    ∃ start origin,
      Opens H p D cfg (Reader.run cfg Reader.initial inputs)
        (Reader.trace cfg Reader.initial [] inputs) start origin
        (hashed p D cfg Reader.initial [] inputs) ∧
      Anchored D (Reader.trace cfg Reader.initial [] inputs) ledger ∧
      (Collides D start origin (hashed p D cfg Reader.initial [] inputs) ledger ∨
        Agrees start (Reader.trace cfg Reader.initial [] inputs)
          (hashed p D cfg Reader.initial [] inputs) ledger) := by
  rcases hashed_journal pinned inputs with forged | ⟨start, origin, opens⟩
  · exact .inl forged
  · exact .inr ⟨start, origin, opens, opens.on_ledger pinned.hash policy ledgerFits⟩

/-- **Some opening against the signer's ledger.** Under the publication
policy, an accepted checkpoint has an opening that is anchored on the
ledger and agrees with it below each verified record, unless two step
frames collide. Otherwise one of its own records holds a forgery. The
opening is some compatible one. For the claims the reader hashed use
`hashed_on_ledger`. -/
theorem accepted_on_ledger {S : Scheme} {H : Honest} {p : Profile} {D : Domain}
    {R : Reading S p} {cfg : Reader.Config} {ledger : List Claim}
    (pinned : Pinned S H p D R cfg) (policy : OnChain H D ledger)
    (ledgerFits : fitsRun D 0 (Publisher.genesis D) ledger)
    {c : Checkpoint} {xs : List Entry} (h : Represents cfg c xs) :
    ForgedAmong S H p D R xs ∨
    ∃ start origin claims, Opens H p D cfg c xs start origin claims ∧
      Anchored D xs ledger ∧
      (Collides D start origin claims ledger ∨ Agrees start xs claims ledger) := by
  rcases journal pinned h with forged | ⟨start, origin, claims, opens⟩
  · exact .inl forged
  · exact .inr ⟨start, origin, claims, opens, opens.on_ledger pinned.hash policy ledgerFits⟩

/-- The hashed claims with the policy violation spelled out: some history
statement in the signer's log entered XMSS off the ledger's chain. The
three alternatives are a violation, a forgery and a collision. They are
not exclusive, and the violation need not concern this reader's records. -/
theorem hashed_or_cause {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} {ledger : List Claim} (pinned : Pinned S H p D R cfg)
    (ledgerFits : fitsRun D 0 (Publisher.genesis D) ledger) (inputs : List Reader.Input) :
    Violation H D ledger ∨ ForgedAmong S H p D R (Reader.trace cfg Reader.initial [] inputs) ∨
    ∃ start origin,
      Opens H p D cfg (Reader.run cfg Reader.initial inputs)
        (Reader.trace cfg Reader.initial [] inputs) start origin
        (hashed p D cfg Reader.initial [] inputs) ∧
      Anchored D (Reader.trace cfg Reader.initial [] inputs) ledger ∧
      (Collides D start origin (hashed p D cfg Reader.initial [] inputs) ledger ∨
        Agrees start (Reader.trace cfg Reader.initial [] inputs)
          (hashed p D cfg Reader.initial [] inputs) ledger) :=
  (policy_or_violation H D ledger).elim
    (fun policy => .inr (hashed_on_ledger pinned policy ledgerFits inputs)) .inl

/-! Each record's own claim, and the entries behind the claims below it. -/

/-- Every verified record stands against the ledger's claim at its own
index. The address is the record's verified address, where the signer
entered XMSS on its document. Nothing is committed at that index yet, or
the committed claim is the record's claim, or the ledger records another
entry for that index. -/
def EachPlaced (H : Honest) (p : Profile) (D : Domain) (start : Nat) (xs : List Entry)
    (claims ledger : List Claim) : Prop :=
  ∀ e ∈ xs, ∃ a, Sealed p D e.endpoint a e.record.document ∧
    Entered H a (context D e.endpoint.k e.endpoint.before) e.record.document ∧
    claims[e.endpoint.k - start]? =
      some (claimOf D e.endpoint.k e.endpoint.before a e.record.document) ∧
    Placed H D ledger a e.endpoint.k e.endpoint.before e.record.document

/-- Every claim below a verified record names the address and the document
digest of an entry into XMSS, made under the context of its own index and
the ledger's commitment there. The digits of the address fit U32, so the
claim's bytes name this one address. A skipped index is included. The
reader still holds no signature for it. -/
def BelowEntered (H : Honest) (D : Domain) (start : Nat) (xs : List Entry)
    (claims ledger : List Claim) : Prop :=
  ∀ e ∈ xs, ∀ j, start ≤ j → j < e.endpoint.k → ∃ a M, (∀ i ∈ a, i < 256 ^ 4) ∧
    claims[j - start]? =
      some (claimOf D j (run D 0 (Publisher.genesis D) (ledger.take j)) a M) ∧
    Entered H a (context D j (run D 0 (Publisher.genesis D) (ledger.take j))) M

/-- **Each verified record against the ledger at its own index.** Assume
the publication policy and a signer that enters XMSS for every committed
claim. The newest record is included. No property of the hash is used. -/
theorem Opens.placed {H : Honest} {p : Profile} {D : Domain} {cfg : Reader.Config}
    {c : Checkpoint} {xs : List Entry} {start : Nat} {origin : Bytes} {claims ledger : List Claim}
    (opens : Opens H p D cfg c xs start origin claims) (policy : OnChain H D ledger)
    (entries : LedgerEntered H D ledger) : EachPlaced H p D start xs claims ledger := by
  intro e mem
  obtain ⟨a, sealed, entered, _, _, found, _⟩ := opens.journal.place e mem
  exact ⟨a, sealed, entered, found, entered.placed policy entries sealed.index⟩

/-- **The entries behind agreeing claims.** Where the claims below a
verified record are the ledger's, and the signer enters XMSS for every
committed claim, each of them names an entry of the signer's log. -/
theorem Agrees.entered {H : Honest} {D : Domain} {start : Nat} {xs : List Entry}
    {claims ledger : List Claim} (agrees : Agrees start xs claims ledger)
    (anchored : Anchored D xs ledger) (entries : LedgerEntered H D ledger) :
    BelowEntered H D start xs claims ledger := by
  intro e mem j lo hi
  have inside := (anchored e mem).1
  have lt : j < ledger.length := by omega
  have near : j - start < e.endpoint.k - start := by omega
  have back : start + (j - start) = j := by omega
  obtain ⟨a, M, digits, eq, entered⟩ := entries j ledger[j] (List.getElem?_eq_getElem lt)
  refine ⟨a, M, digits, ?_, entered⟩
  have at_j := congrArg (fun l : List Claim => l[j - start]?) (agrees e mem)
  simp only at at_j
  rw [List.getElem?_take_of_lt near, List.getElem?_drop, back, List.getElem?_take_of_lt hi,
    List.getElem?_eq_getElem lt, eq] at at_j
  exact at_j

/-- **The hashed claims against a signer that enters XMSS for every
committed claim.** Run the reader over any inputs. Unless an accepted
record holds a forgery, each verified record stands against the ledger's
claim at its own index, the newest included. And each claim the reader
hashed below a verified record names an entry of the signer's log, unless
a step frame the reader hashed collides with a step frame of the ledger. -/
theorem hashed_entries {S : Scheme} {H : Honest} {p : Profile} {D : Domain} {R : Reading S p}
    {cfg : Reader.Config} {ledger : List Claim} (pinned : Pinned S H p D R cfg)
    (policy : OnChain H D ledger) (entries : LedgerEntered H D ledger)
    (ledgerFits : fitsRun D 0 (Publisher.genesis D) ledger) (inputs : List Reader.Input) :
    ForgedAmong S H p D R (Reader.trace cfg Reader.initial [] inputs) ∨
    ∃ start origin,
      Opens H p D cfg (Reader.run cfg Reader.initial inputs)
        (Reader.trace cfg Reader.initial [] inputs) start origin
        (hashed p D cfg Reader.initial [] inputs) ∧
      EachPlaced H p D start (Reader.trace cfg Reader.initial [] inputs)
        (hashed p D cfg Reader.initial [] inputs) ledger ∧
      (Collides D start origin (hashed p D cfg Reader.initial [] inputs) ledger ∨
        BelowEntered H D start (Reader.trace cfg Reader.initial [] inputs)
          (hashed p D cfg Reader.initial [] inputs) ledger) := by
  rcases hashed_on_ledger pinned policy ledgerFits inputs with
    forged | ⟨start, origin, opens, anchored, rest⟩
  · exact .inl forged
  · exact .inr ⟨start, origin, opens, opens.placed policy entries,
      rest.imp id fun agrees => agrees.entered anchored entries⟩

/-- **A reader of the executable publisher.** The acceptance contract is
stated for the signing log of any publisher run, with that run's profile,
root bytes, hash and one application. The ledger is the list of claims in
the rows the run committed for that application. The publisher keeps the
policy. So below each verified record only a forgery in an accepted
record or a collision with a frame the reader hashed can separate the
hashed claims from those rows. The claim of the newest record is not
compared: its signature may have entered XMSS without a commit. -/
theorem published {S : Scheme} (cfg : Publisher.Config) (m : Signing.Material)
    (t : Signing.Trace) (cmds : List Publisher.Command)
    (same : Signing.calls cfg.profile t = Publisher.calls cfg Publisher.initial cmds)
    (app : Bytes) {R : Reading S cfg.profile} {reader : Reader.Config}
    (pinned : Pinned S (Signing.honest cfg.profile m t) cfg.profile (cfg.domain app) R reader)
    (inputs : List Reader.Input) :
    let ledger := ((Publisher.run cfg Publisher.initial cmds).book app).map Publisher.Row.claim
    let xs := Reader.trace reader Reader.initial [] inputs
    let claims := hashed cfg.profile (cfg.domain app) reader Reader.initial [] inputs
    ForgedAmong S (Signing.honest cfg.profile m t) cfg.profile (cfg.domain app) R xs ∨
    ∃ start origin,
      Opens (Signing.honest cfg.profile m t) cfg.profile (cfg.domain app) reader
        (Reader.run reader Reader.initial inputs) xs start origin claims ∧
      Anchored (cfg.domain app) xs ledger ∧
      (Collides (cfg.domain app) start origin claims ledger ∨ Agrees start xs claims ledger) :=
  hashed_on_ledger pinned (Publisher.on_chain cfg m t cmds same app)
    ((Publisher.reachable cfg cmds).histories app).fits inputs

/-- **A reader of the executable publisher, entry by entry.** The same
setting as `published`. The publisher keeps the policy and enters XMSS for
every row it commits. So, unless an accepted record holds a forgery, each
verified record names the next free index, or its claim is the committed
row's claim, or the signing log holds another entry for that index and
the row records that one. And unless a hashed step frame collides with
one of the rows, every claim the reader hashed below a verified record
names an entry of the publisher's signing log. That holds for a skipped
index too. It gives the reader no signature for it, and it says nothing
about the bytes any row stores. -/
theorem published_entries {S : Scheme} (cfg : Publisher.Config) (m : Signing.Material)
    (t : Signing.Trace) (cmds : List Publisher.Command)
    (same : Signing.calls cfg.profile t = Publisher.calls cfg Publisher.initial cmds)
    (app : Bytes) {R : Reading S cfg.profile} {reader : Reader.Config}
    (pinned : Pinned S (Signing.honest cfg.profile m t) cfg.profile (cfg.domain app) R reader)
    (inputs : List Reader.Input) :
    let H := Signing.honest cfg.profile m t
    let ledger := ((Publisher.run cfg Publisher.initial cmds).book app).map Publisher.Row.claim
    let xs := Reader.trace reader Reader.initial [] inputs
    let claims := hashed cfg.profile (cfg.domain app) reader Reader.initial [] inputs
    ForgedAmong S H cfg.profile (cfg.domain app) R xs ∨
    ∃ start origin,
      Opens H cfg.profile (cfg.domain app) reader (Reader.run reader Reader.initial inputs)
        xs start origin claims ∧
      EachPlaced H cfg.profile (cfg.domain app) start xs claims ledger ∧
      (Collides (cfg.domain app) start origin claims ledger ∨
        BelowEntered H (cfg.domain app) start xs claims ledger) :=
  hashed_entries pinned (Publisher.on_chain cfg m t cmds same app)
    (Publisher.ledger_entered cfg m t cmds same app)
    ((Publisher.reachable cfg cmds).histories app).fits inputs

end Cylor.History
