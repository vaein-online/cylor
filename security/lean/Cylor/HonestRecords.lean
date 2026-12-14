/- From a returned XMSS call to the record the offline verifier checks. -/
import Cylor.SigningKeys
import Cylor.Verify

namespace Cylor.Crypto.V3.Instance

open Wire Allocator

variable {p : Profile} (hashes : Hashes Id) (inst : Instance p) (root : Root)

/-- The host's obligation at a return. The prepared frame and cached slot
come from this instance. One of its blocks returned the appended bytes
for this exact reservation. No decoding or verification is assumed. -/
def HonestReturn (n : Nat) (pl : Plan) (req : Request) (record : Bytes) : Prop :=
  ∃ slot i block framed sig,
    locate? p pl.address = some (slot, i) ∧
    block ∈ (inst.slotKeys hashes slot).blocks ∧
    inst.frame hashes (inst.slotKeys hashes) root.identifier (pl.call req) = some framed ∧
    Xmss.signReserved hashes block ⟨n, .reserved pl req⟩ n framed.input = some sig ∧
    record = framed.header ++ sig

/-- The host with checkpoints can return exactly the same record bytes
as the tail walk. In particular this includes the selected block, the
reserved XMSS call and the header prepended to its answer. -/
theorem cached_return_iff (n : Nat) (pl : Plan) (req : Request) (record : Bytes) :
    (∃ slot i block framed sig,
      locate? p pl.address = some (slot, i) ∧
      block ∈ (inst.slotKeys hashes slot).blocks ∧
      inst.frame hashes (inst.slotKeys hashes) root.identifier (pl.call req)
        (some (inst.slotKeys hashes slot).chain) = some framed ∧
      Xmss.signReserved hashes block ⟨n, .reserved pl req⟩ n framed.input = some sig ∧
      record = framed.header ++ sig) ↔ inst.HonestReturn hashes root n pl req record := by
  unfold HonestReturn
  apply exists_congr
  intro slot
  apply exists_congr
  intro i
  by_cases located : locate? p pl.address = some (slot, i)
  · simp only [inst.frame_cached hashes (inst.slotKeys hashes) root.identifier (pl.call req) located]
  · simp [located]

/-- Retain the origin of a record even after activation has discarded
the volatile reservation. A certificate has no document. -/
def Signed (address : List Nat) (doc : Option Request) (record : Bytes) : Prop :=
  ∃ n pl req, pl.call req = ⟨address, doc⟩ ∧ inst.HonestReturn hashes root n pl req record

theorem plan_dimensions {pl : Plan} (sound : Sound (Signer.shape p) pl) :
    pl.address.length + pl.remaining.length = p.depth ∧ ∀ i ∈ pl.address, i < p.width := by
  have h := Signing.dimensions (b := p.width) sound.located
    (fun _ hx => (List.mem_replicate.mp hx).2)
  change _ + _ = (List.replicate p.depth p.width).length ∧ _ at h
  rwa [List.length_replicate] at h

/-- Every sound reservation admits a return, including at the final
digit of a slot. The block at the quotient is present and signs at the
remainder, while a non-bottom address also has a child descriptor. -/
theorem honest_return_exists {pl : Plan} (sound : Sound (Signer.shape p) pl)
    (n : Nat) (req : Request) : ∃ record, inst.HonestReturn hashes root n pl req record := by
  obtain ⟨len, bounds⟩ := plan_dimensions sound
  obtain ⟨P, i, addr⟩ : ∃ P i, pl.address = P ++ [i] := by
    rcases List.eq_nil_or_concat pl.address with empty | ⟨P, i, eq⟩
    · exact absurd empty sound.located.nonempty
    · exact ⟨P, i, by simpa using eq⟩
  rw [addr, List.length_append, List.length_singleton] at len
  rw [addr] at bounds
  have hi := bounds i (by simp)
  let slot : Slot p := ⟨P, by omega, fun j hj => bounds j (by simp [hj])⟩
  have slotOk : slot? p P = some slot := dif_pos slot.property
  have located : locate? p pl.address = some (slot, ⟨i, hi⟩) := by simp [addr, locate?, slotOk, hi]
  obtain ⟨framed, frameEq⟩ : ∃ f,
      inst.frame hashes (inst.slotKeys hashes) root.identifier (pl.call req) = some f := by
    by_cases bottom : pl.remaining = []
    · simp [frame, Plan.call, bottom, located]
      exact ⟨_, rfl⟩
    · have depth : (P ++ [i]).length < p.depth := by
        have : pl.remaining.length ≠ 0 := by simpa using bottom
        simp only [List.length_append, List.length_singleton]
        omega
      let child : Slot p := ⟨P ++ [i], depth, bounds⟩
      have next : slot? p pl.address = some child := by rw [addr]; exact dif_pos child.property
      have enc := Codec.encode_iff.mpr ⟨inst.setup_valid hashes child, rfl⟩
      simp [frame, Plan.call, bottom, located, next, slotKeys_descriptor, frameChild, enc]
      exact ⟨_, rfl⟩
  let t : Fin (keys p.width) := ⟨i / 2 ^ height p.width, key_in_range p.low.isLt hi⟩
  let block := Xmss.generate hashes inst.prk slot t
  have cached : block ∈ (inst.slotKeys hashes slot).blocks := by
    simp only [slotKeys, slotKeysUsing, Id.bind_eq, Id.pure_eq, List.mapM_id, List.mem_map]
    refine ⟨t, List.mem_iff_getElem.mpr ⟨t.val, ?_, ?_⟩, rfl⟩
    · rw [List.length_finRange]
      exact t.isLt
    · rw [List.getElem_finRange]
      rfl
  let q : Fin (2 ^ height p.width) :=
    ⟨i % 2 ^ height p.width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have matchLeaf : block.reservedLeaf? ⟨n, .reserved pl req⟩ n = some q := by
    have here : block.slot.val = P := rfl
    have number : block.number.val = i / 2 ^ height p.width := rfl
    simp [Xmss.Block.reservedLeaf?, addr, here, hi, number, q, guard]
  obtain ⟨bytes, _, signed, _⟩ := Xmss.sign_shape hashes _ _ _ framed.input matchLeaf
  exact ⟨_, slot, ⟨i, hi⟩, block, framed, bytes, located, cached, frameEq, signed, rfl⟩

private theorem level (slot : Slot p) (i : Fin p.width) (pl : Plan) (req : Request)
    (n : Nat) (input bytes : Bytes) (block : Xmss.Block p)
    (cached : block ∈ (inst.slotKeys hashes slot).blocks)
    (addr : pl.address = slot.val ++ [i.val])
    (signed : Xmss.signReserved hashes block ⟨n, .reserved pl req⟩ n input = some bytes) :
    ∃ sig, (xmssSignature p).valid sig ∧ bytes = (xmssSignature p).put sig ∧
      sig.leaf = i.val % 2 ^ height p.width ∧
      verifyLevel hashes p inst.id (inst.setup hashes slot) slot.val i.val
        (ofArray (inst.disclose hashes slot i).val) input sig = true := by
  simp only [slotKeys, slotKeysUsing, Id.bind_eq, Id.pure_eq, List.mapM_id, List.mem_map] at cached
  obtain ⟨t, _, rfl⟩ := cached
  let s : State := ⟨n, .reserved pl req⟩
  change Xmss.signReserved hashes (Xmss.generate hashes inst.prk slot t) s n input = _ at signed
  cases ok : (Xmss.generate hashes inst.prk slot t).reservedLeaf? s n with
  | none => simp only [Xmss.signReserved, ok, Id.pure_eq] at signed; contradiction
  | some q =>
    obtain ⟨_, _, _, j, phase, last, _, _, number, leaf⟩ := Xmss.Block.reservation ok
    cases phase
    rw [addr, List.getLast?_concat] at last
    cases last
    change i.val / 2 ^ height p.width = t.val at number
    obtain ⟨out, sig, eq, _, decoded, index⟩ := Xmss.sign_shape hashes _ _ _ input ok
    rw [signed] at eq
    cases eq
    obtain ⟨valid, put⟩ := Codec.encode_iff.mp (Codec.decode_iff.mp decoded)
    obtain ⟨out, eq, passed⟩ := Xmss.verify_honest hashes _ _ _ _ _ input ok
    rw [signed] at eq
    cases eq
    refine ⟨sig, valid, put, index.trans leaf, ?_⟩
    have slotOk : slot? p slot.val = some slot := dif_pos slot.property
    have endpointEq : (inst.setup hashes slot).endpoint =
        ofArray (endpoint hashes inst.id slot inst.prk).val := rfl
    have selected := inst.setup_select hashes slot i
    dsimp only at selected
    rw [show (⟨i.val / 2 ^ height p.width, key_in_range p.low.isLt i.isLt⟩ :
      Fin (keys p.width)) = t from Fin.ext number] at selected
    rw [put, leaf] at passed
    simp only [verifyLevel, selected, slotOk, endpointEq, digest_roundtrip, dif_pos i.isLt,
      Id.bind_eq, passed, if_true]
    exact verify_disclosure hashes inst.id slot inst.prk i

private theorem signed_level (slot : Slot p) {i : Nat} {doc : Option Request} {record : Bytes}
    (made : inst.Signed hashes root (slot.val ++ [i]) doc record) :
    ∃ (hi : i < p.width) (framed : Framed) (sig : XmssSignature),
      inst.frame hashes (inst.slotKeys hashes) root.identifier ⟨slot.val ++ [i], doc⟩ =
        some framed ∧
      (xmssSignature p).valid sig ∧ record = framed.header ++ (xmssSignature p).put sig ∧
      sig.leaf = i % 2 ^ height p.width ∧
      verifyLevel hashes p inst.id (inst.setup hashes slot) slot.val i
        (ofArray (inst.disclose hashes slot ⟨i, hi⟩).val) framed.input sig = true := by
  obtain ⟨n, pl, req, call, here, j, block, framed, bytes, located, cached, frame, signed,
    rfl⟩ := made
  have addr : pl.address = slot.val ++ [i] := congrArg Call.address call
  rw [call] at frame
  have slotOk : slot? p slot.val = some slot := dif_pos slot.property
  rw [addr] at located
  by_cases hi : i < p.width
  · have eq : locate? p (slot.val ++ [i]) = some (slot, ⟨i, hi⟩) := by
      simp [locate?, slotOk, hi]
    rw [eq] at located
    cases located
    obtain ⟨sig, valid, put, leaf, ok⟩ :=
      level hashes inst slot ⟨i, hi⟩ pl req n _ _ _ cached addr signed
    exact ⟨hi, framed, sig, frame, valid, by rw [put], leaf, ok⟩
  · simp [locate?, slotOk, hi] at located

private theorem size64 (x : Digest64) : (ofArray x.val).length = 64 := by
  simpa [ofArray, ByteArray.size] using x.property

theorem signed_message (slot : Slot p) {i : Nat} {req : Request} {record : Bytes}
    (made : inst.Signed hashes root (slot.val ++ [i]) (some req) record) :
    ∃ msg, (messageRecord p).valid msg ∧ record = (messageRecord p).put msg ∧
      msg.position = i ∧
      verifyRecords hashes p inst.id (ofArray root.identifier.val) req.context req.message
        (inst.setup hashes slot) slot.val [] msg = true := by
  obtain ⟨hi, framed, sig, framedEq, valid, put, leaf, ok⟩ :=
    signed_level hashes inst root slot made
  have slotOk : slot? p slot.val = some slot := dif_pos slot.property
  simp [frame, locate?, slotOk, hi, frameMessage] at framedEq
  cases Option.some.inj framedEq
  let x := inst.disclose hashes slot ⟨i, hi⟩
  refine ⟨⟨i, ofArray x.val, sig⟩, ⟨⟨hi, size64 x, valid⟩, leaf⟩, ?_, rfl, ?_⟩
  · rw [put]
    exact List.append_assoc ..
  · rw [verifyRecords]
    exact ok

theorem signed_child (slot : Slot p) {i : Nat} {record : Bytes}
    (made : inst.Signed hashes root (slot.val ++ [i]) none record) :
    ∃ (child : Slot p) (c : Child), child.val = slot.val ++ [i] ∧
      (childRecord p).valid c ∧ record = (childRecord p).put c ∧
      c.position = i ∧ c.next = inst.setup hashes child ∧
      verifyLevel hashes p inst.id (inst.setup hashes slot) slot.val c.position c.disclosure
        (childInput (ofArray root.identifier.val) slot.val c.position c.disclosure
          ((descriptor p).put c.next)) c.sig = true := by
  obtain ⟨hi, framed, sig, framedEq, valid, put, leaf, ok⟩ :=
    signed_level hashes inst root slot made
  have slotOk : slot? p slot.val = some slot := dif_pos slot.property
  cases childEq : slot? p (slot.val ++ [i]) with
  | none => simp [frame, locate?, slotOk, hi, childEq] at framedEq
  | some child =>
    have next : child.val = slot.val ++ [i] := childSlot_iff.mp childEq
    have depth := child.property.1
    rw [next, List.length_append, List.length_singleton] at depth
    have desc := inst.setup_valid hashes child
    have enc := Codec.encode_iff.mpr ⟨desc, rfl⟩
    simp [frame, locate?, slotOk, hi, childEq, slotKeys_descriptor, frameChild, enc] at framedEq
    cases Option.some.inj framedEq
    let x := inst.disclose hashes slot ⟨i, hi⟩
    refine ⟨child, ⟨i, ofArray x.val, inst.setup hashes child, sig⟩, next,
      ⟨⟨hi, size64 x, desc, valid⟩, by omega, leaf⟩, ?_, rfl, rfl, ok⟩
    rw [put]
    simp only [List.append_assoc]
    rfl

/-- At each parent position the stored bytes came from an honest child
call on the path so far. The last digit is reserved for the next call. -/
inductive Parents : List Nat → List Nat → List Bytes → Prop
  | last {P i} : Parents P [i] []
  | down {P i cert rest records} :
      inst.Signed hashes root (P ++ [i]) none cert →
      Parents (P ++ [i]) rest records →
      Parents P (i :: rest) (cert :: records)

private theorem records_honest {P suffix : List Nat} {certs : List Bytes}
    (parents : inst.Parents hashes root P suffix certs) (slot : Slot p) (path : slot.val = P)
    {req : Request} {record : Bytes}
    (message : inst.Signed hashes root (P ++ suffix) (some req) record) :
    ∃ sig : Signature, (∀ c ∈ sig.children, (childRecord p).valid c) ∧
      (messageRecord p).valid sig.message ∧ sig.address = suffix ∧
      certs.flatten ++ record =
        sig.children.flatMap (childRecord p).put ++ (messageRecord p).put sig.message ∧
      verifyRecords hashes p inst.id (ofArray root.identifier.val) req.context req.message
        (inst.setup hashes slot) P sig.children sig.message = true := by
  induction parents generalizing slot with
  | last =>
    subst path
    obtain ⟨msg, valid, put, pos, ok⟩ := signed_message hashes inst root slot message
    exact ⟨⟨[], msg⟩, by simp, valid, by simp [Signature.address, pos], put, ok⟩
  | @down P i cert rest records made _ ih =>
    subst P
    obtain ⟨child, c, next, valid, put, pos, desc, ok⟩ := signed_child hashes inst root slot made
    obtain ⟨sig, cs, msg, address, bytes, passed⟩ := ih child next (by simpa using message)
    refine ⟨⟨c :: sig.children, sig.message⟩, ?_, msg, ?_, ?_, ?_⟩
    · simpa using And.intro valid cs
    · simp [Signature.address, pos, ← address]
    · simp only [List.flatten_cons, List.append_assoc, put, bytes, List.flatMap_cons]
    · simp only [verifyRecords, Id.bind_eq, ok, if_true]
      rw [desc, pos, passed]

/-- Assemble the exact detached bytes from the cached certificates and
the returned message. Both the key and the signature must decode. -/
theorem verify_records {address : List Nat} {certs : List Bytes} {req : Request} {record : Bytes}
    (key : inst.root hashes = some root)
    (depth : address.length = p.depth) (fits : Fits req.context ∧ Fits req.message)
    (parents : inst.Parents hashes root [] address certs)
    (message : inst.Signed hashes root address (some req) record) :
    verify hashes root.bytes req.context req.message (p.toByte :: (certs.flatten ++ record)) =
      some address := by
  obtain ⟨sig, children, msg, addr, bytes, ok⟩ :=
    records_honest hashes inst root parents (rootSlot p) rfl message
  have count : sig.children.length = p.depth - 1 := by
    rw [← addr, Signature.address, List.length_append, List.length_map,
      List.length_singleton] at depth
    omega
  have valid : (signature p).valid sig := ⟨⟨count, children⟩, msg⟩
  have decoded : (signature p).decode (p.toByte :: (certs.flatten ++ record)) = some sig :=
    Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨valid, by rw [bytes]; rfl⟩)
  obtain ⟨_, eq, pk⟩ := inst.root_correct hashes
  rw [eq, Option.some.injEq] at key
  subst root
  simp only [verify, pk, decoded, digest_roundtrip, if_pos fits, Id.bind_eq, Id.pure_eq,
    ok, if_true, addr]

end Cylor.Crypto.V3.Instance
