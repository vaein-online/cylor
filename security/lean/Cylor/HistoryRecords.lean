/-
History revision 2 wire records. Decoding neither authenticates a package
nor establishes continuity, ordering or coverage of the supplied entries.
-/
import Cylor.Records
import Cylor.Crypto

namespace Cylor.Wire

open Codec

structure Package where
  index : Nat
  before : Bytes
  sig : Signature

/-- Read all U384 claims. The reader needs the signed index even when
it exceeds the physical ordinal. Publication uses Profile.encodeIndex. -/
def historyPackage (p : Profile) : Codec Package :=
  let fields := (uint .u384).pair ((bytes 64).pair (signature p))
  fields.record (fun (k, c, s) => ⟨k, c, s⟩) (fun x => (x.index, x.before, x.sig))
    (fun _ => rfl) (fun _ => rfl)

theorem package_size (p : Profile) : (historyPackage p).size = p.sizes.package := by
  change 48 + (64 + (signature p).size) = 48 + 64 + p.sizes.signature
  rw [signature_size, Nat.add_assoc]

theorem package_valid {p : Profile} {x} :
    (historyPackage p).valid x ↔
    x.index < 256 ^ 48 ∧ x.before.length = 64 ∧ (signature p).valid x.sig := Iff.rfl

structure SkipEntry where
  address : List Nat
  digest : Bytes

def skipEntry (p : Profile) : Codec SkipEntry :=
  let fields := ((digit p).many p.depth).pair (bytes 64)
  fields.record (fun (a, e) => ⟨a, e⟩) (fun x => (x.address, x.digest))
    (fun _ => rfl) (fun _ => rfl)

theorem skip_size (p : Profile) : (skipEntry p).size = p.sizes.skip := by
  change p.depth * 4 + 64 = 4 * p.depth + 64
  rw [Nat.mul_comm]

theorem skip_valid {p : Profile} {x} :
    (skipEntry p).valid x ↔
    (x.address.length = p.depth ∧ ∀ i ∈ x.address, i < p.width) ∧ x.digest.length = 64 :=
  Iff.rfl

theorem skip_bytes (p : Profile) (x : SkipEntry) :
    (skipEntry p).put x = pathEnc x.address ++ x.digest := by
  change x.address.flatMap (be 4) ++ x.digest = _
  congr 1
  induction x.address with
  | nil => rfl
  | cons i xs ih => rw [List.flatMap_cons, ih, pathEnc]

private def foldEntries (p : Profile) (step : α → SkipEntry → α) :
    Nat → Bytes → α → Option α
  | 0, input, acc => if input.isEmpty then some acc else none
  | n+1, input, acc =>
    match (skipEntry p).read input with
    | none => none
    | some (x, rest) => foldEntries p step n rest (step acc x)

/-- Count is the gap between the endpoints. Compare the quotient and
remainder before decoding even one entry. The loop retains only the
user's accumulator and the unread suffix. -/
def foldBridge (p : Profile) (count : Nat) (input : Bytes)
    (step : α → SkipEntry → α) (init : α) : Option α :=
  if p.bridgeFits count input.length then foldEntries p step count input init else none

private theorem foldEntries_iff {p count input} {step : α → SkipEntry → α} {init result} :
    foldEntries p step count input init = some result ↔
    ∃ xs : List SkipEntry, xs.length = count ∧ (∀ x ∈ xs, (skipEntry p).valid x) ∧
      input = xs.flatMap (skipEntry p).put ∧ result = xs.foldl step init := by
  induction count generalizing input init with
  | zero =>
    constructor
    · intro h
      cases input with
      | nil => exact ⟨[], rfl, by simp, rfl, (Option.some.inj h).symm⟩
      | cons => contradiction
    · rintro ⟨xs, len, _, rfl, rfl⟩
      cases xs with
      | nil => rfl
      | cons => contradiction
  | succ n ih =>
    rw [foldEntries]
    constructor
    · split
      · simp
      · next x rest h =>
        intro ok
        obtain ⟨valid, rfl⟩ := (skipEntry p).read_iff.mp h
        obtain ⟨xs, len, good, rfl, rfl⟩ := ih.mp ok
        exact ⟨x :: xs, by simp [len], List.forall_mem_cons.mpr ⟨valid, good⟩, rfl, rfl⟩
    · rintro ⟨xs, len, good, rfl, rfl⟩
      cases xs with
      | nil => simp at len
      | cons x xs =>
        obtain ⟨valid, rest⟩ := List.forall_mem_cons.mp good
        rw [List.flatMap_cons, (skipEntry p).read_iff.mpr
          (show _ ∧ _ = _ ++ xs.flatMap (skipEntry p).put from ⟨valid, rfl⟩)]
        exact ih.mpr ⟨xs, Nat.succ.inj len, rest, rfl, rfl⟩

/-- The streaming parser accepts exactly a canonical concatenation of
the requested number of entries and applies the step in wire order. -/
theorem foldBridge_iff {p count input} {step : α → SkipEntry → α} {init result} :
    foldBridge p count input step init = some result ↔
    ∃ xs, ((skipEntry p).many count).encode xs = some input ∧ result = xs.foldl step init := by
  rw [foldBridge, Option.ite_none_right_eq_some, foldEntries_iff]
  constructor
  · rintro ⟨_, xs, len, good, eq, out⟩
    exact ⟨xs, encode_iff.mpr ⟨⟨len, good⟩, eq⟩, out⟩
  · rintro ⟨xs, enc, out⟩
    obtain ⟨ok, rfl⟩ := encode_iff.mp enc
    refine ⟨Profile.bridge_iff.mpr ?_, xs, ok.1, ok.2, rfl, out⟩
    rw [((skipEntry p).many count).length ok]
    change count * (skipEntry p).size = _
    rw [skip_size]

/- ByteArray has a constant-time size. Slice before converting to Bytes:
projecting input.data here would box the entire bridge on every step. -/
private def entryAt (p : Profile) (input : ByteArray) (offset : Nat) :=
  (skipEntry p).decode (ofArray (input.extract offset (offset + p.sizes.skip)))

@[specialize] private def foldAt {m : Type → Type} [Monad m] (p : Profile)
    (input : ByteArray) (step : α → SkipEntry → m α) : Nat → Nat → α → m (Option α)
  | 0, offset, acc => pure (if offset = input.size then some acc else none)
  | n+1, offset, acc => do
    let some x := entryAt p input offset | return none
    foldAt p input step n (offset + p.sizes.skip) (← step acc x)

def foldBridgeM {m : Type → Type} [Monad m] (p : Profile) (count : Nat) (input : ByteArray)
    (step : α → SkipEntry → m α) (init : α) : m (Option α) :=
  if p.bridgeFits count input.size then foldAt p input step count 0 init else pure none

/-- The two walks decode the same entry at each offset. Only the step can
have effects, including when a later entry fails to decode. -/
theorem foldBridgeM_related {m n : Type → Type} [Monad m] [Monad n] (R : Crypto.Related m n)
    (p : Profile) (count : Nat) (input : ByteArray) {f : α → SkipEntry → m α}
    {g : α → SkipEntry → n α} (same : ∀ a x, R.rel (f a x) (g a x)) (init : α) :
    R.rel (foldBridgeM p count input f init) (foldBridgeM p count input g init) := by
  unfold foldBridgeM
  split
  · next fits =>
    clear fits
    suffices ∀ offset, R.rel (foldAt p input f count offset init)
        (foldAt p input g count offset init) from this 0
    induction count generalizing init with
    | zero => exact fun _ => R.pure _
    | succ count ih =>
      intro offset
      simp only [foldAt]
      split
      · exact R.bind (same _ _) fun _ => ih _ _
      · exact R.pure _
  · exact R.pure _

private theorem read_at (p : Profile) (input : ByteArray) (offset : Nat) :
    (skipEntry p).read ((ofArray input).drop offset) =
      (entryAt p input offset).map fun x => (x, (ofArray input).drop (offset + p.sizes.skip)) := by
  have slice : entryAt p input offset =
      (skipEntry p).decode (((ofArray input).drop offset).take p.sizes.skip) := by
    simp [entryAt, ofArray, ByteArray.extract, ByteArray.copySlice, ByteArray.empty,
      ByteArray.mkEmpty, Nat.add_sub_cancel_left]
  rw [slice, ← List.drop_drop]
  generalize (ofArray input).drop offset = xs
  apply Option.ext
  rintro ⟨x, rest⟩
  rw [Option.mem_def, Option.mem_def, (skipEntry p).read_iff, Option.map_eq_some']
  constructor
  · rintro ⟨ok, rfl⟩
    rw [← skip_size, ← (skipEntry p).length ok]
    exact ⟨x, Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨ok, by simp⟩), by simp⟩
  · rintro ⟨y, h, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨ok, bytes⟩ := Codec.encode_iff.mp (Codec.decode_iff.mp h)
    exact ⟨ok, bytes ▸ (List.take_append_drop p.sizes.skip xs).symm⟩

private theorem foldAt_eq (p : Profile) (input : ByteArray) (step : α → SkipEntry → Id α)
    (n offset : Nat) (init : α) (size : input.size = offset + n * p.sizes.skip) :
    foldAt p input step n offset init =
      foldEntries p step n ((ofArray input).drop offset) init := by
  induction n generalizing offset init with
  | zero =>
    simp at size
    have len : (ofArray input).length = offset := by simp [ofArray, ← size, ByteArray.size]
    rw [foldAt, foldEntries, ← len, List.drop_length, len, size]
    simp
  | succ n ih =>
    rw [foldAt, foldEntries, read_at]
    cases entryAt p input offset with
    | none => rfl
    | some x =>
      rw [Nat.succ_mul] at size
      exact ih _ (step init x) (by omega)

/-- The byte-array implementation and the proved list parser consume
the same entries, in the same order, for every deterministic step. -/
theorem foldBridgeM_eq (p : Profile) (count : Nat) (input : ByteArray)
    (step : α → SkipEntry → Id α) (init : α) :
    foldBridgeM p count input step init = foldBridge p count (ofArray input) step init := by
  have len : (ofArray input).length = input.size := by simp [ofArray, ByteArray.size]
  rw [foldBridgeM, foldBridge, len]
  split
  · next h =>
    simpa using foldAt_eq p input step count 0 init (by simpa using Profile.bridge_iff.mp h)
  · rfl

end Cylor.Wire
