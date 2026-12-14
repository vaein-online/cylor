/-
A chain transport for v3 signatures. Input: what a chain holds for one
root, and a payload that leaves out the parent certificates held there.
The chain rebuilds the detached signature and runs the unchanged §5
verifier on it.
Result: an accepted payload is a detached signature that `verify` accepts
at the same address, and a refused payload leaves the state as it was.
-/
import Cylor.Verify

namespace Cylor.Crypto.V3.Compact

open Wire

/-- What a chain keeps for one root. It is chain state: every node holds
the same value at the same block, and a reorganisation restores it. -/
structure State where
  /-- The pinned public key. Byte 4 is the profile. -/
  key : Bytes
  /-- Parent certificates exactly as sent, root first. -/
  held : List Bytes

/-- A root before its first signature: the key and no certificate. -/
def State.init (key : Bytes) : State := ⟨key, []⟩

/-- Payload bytes when `k` certificates are left out. With none left out
the payload is the detached signature, profile byte included. -/
def sent (p : Profile) (k : Nat) : Nat :=
  if k = 0 then (signature p).size
  else (p.depth - 1 - k) * (childRecord p).size + (messageRecord p).size

/-- Look for the count below `bound` whose payload has `n` bytes. -/
def search (p : Profile) (n : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if sent p k = n then some k else search p n k

/-- How many certificates a payload of `n` bytes leaves out. The length
alone tells: no byte of the payload says it. -/
def omitted (p : Profile) (n : Nat) : Option Nat := search p n p.depth

/-- The detached signature: the profile byte, the first `k` held
certificates, then the payload. A payload of full length is the signature
itself and uses nothing held. Fewer than `k` held certificates, or one of
another size, is a refusal. -/
def rebuild (p : Profile) (held : List Bytes) (payload : Bytes) : Option Bytes :=
  match omitted p payload.length with
  | none => none
  | some k =>
    if k = 0 then some payload
    else if (held.take k).length = k ∧ ∀ c ∈ held.take k, c.length = (childRecord p).size then
      some (p.toByte :: ((held.take k).flatten ++ payload))
    else none

/-- What a sender transmits: the detached signature without its profile
byte and first `k` certificates, or all of it when `k = 0`. -/
def cut (p : Profile) (k : Nat) (signature : Bytes) : Bytes :=
  if k = 0 then signature else signature.drop (1 + k * (childRecord p).size)

/-- A detached signature cut at its record boundaries. No field is read. -/
def layout (p : Profile) : Codec (List Bytes × Bytes) :=
  Codec.tagged [p.toByte] <|
    ((Codec.bytes (childRecord p).size).many (p.depth - 1)).pair
      (Codec.bytes (messageRecord p).size)

/-- The parent certificates of a detached signature, root first. -/
def certificates (p : Profile) (signature : Bytes) : List Bytes :=
  match (layout p).decode signature with
  | some (cs, _) => cs
  | none => []

/-- The position a certificate opens: its first four bytes. -/
def digit (certificate : Bytes) : Nat := value (certificate.take 4)

/-- The slot that the held certificates lead to. -/
def State.path (st : State) : List Nat := st.held.map digit

/-- Dictionary order on paths. The empty path comes first. -/
def earlier : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | i :: P, j :: Q => i < j || (i == j && earlier P Q)

/-- Keep the certificates of an accepted signature only when its slot
comes after the one held. The held path never moves back, and a signature
from the same slot changes nothing. -/
def adopt (p : Profile) (st : State) (address : List Nat) (signature : Bytes) : State :=
  if earlier st.path address.dropLast then { st with held := certificates p signature }
  else st

structure Accepted where
  /-- The authenticated address, as `verify` returns it. -/
  address : List Nat
  /-- The detached signature, rebuilt. An offline reader needs nothing else. -/
  signature : Bytes

structure Transaction where
  context : Bytes
  message : Bytes
  payload : Bytes

section Run

variable {m : Type → Type} [Monad m] (hashes : Hashes m)

/-- One transaction against the chain's state for its root. The verdict
and the next state depend on these arguments and on nothing else. -/
def step (st : State) (context message payload : Bytes) : m (Option Accepted × State) :=
  match TrustedKey.decode st.key with
  | none => pure (none, st)
  | some key =>
    match rebuild key.profile st.held payload with
    | none => pure (none, st)
    | some signature => do
      match ← verify hashes st.key context message signature with
      | none => pure (none, st)
      | some address =>
        pure (some ⟨address, signature⟩, adopt key.profile st address signature)

/-- `replay` with the verdicts so far, newest first. Nothing waits for the
recursive call, so a long history needs no stack. -/
def replayFrom (done : List (Option Accepted)) :
    State → List Transaction → m (List (Option Accepted) × State)
  | st, [] => pure (done.reverse, st)
  | st, t :: ts => do
    let (out, next) ← step hashes st t.context t.message t.payload
    replayFrom (out :: done) next ts

/-- The root's transactions in chain order. This is how a reader without
the chain's state recovers every detached signature. -/
def replay (st : State) (ts : List Transaction) : m (List (Option Accepted) × State) :=
  replayFrom hashes [] st ts

end Run

section Related

variable {m n : Type → Type} [Monad m] [Monad n] (R : Related m n) {h : Hashes m}
  {k : Hashes n} (same : R.Providers h k)
include same

/-- One step under two related providers: the verdict and the next state
together, as one value. -/
theorem step_related (st : State) (context message payload : Bytes) :
    R.rel (step h st context message payload) (step k st context message payload) := by
  unfold step
  split
  · exact R.pure _
  · split
    · exact R.pure _
    · refine R.bind (verify_related R same _ _ _ _) fun _ => ?_
      split <;> exact R.pure _

private theorem replayFrom_related : ∀ (ts : List Transaction) (done : List (Option Accepted))
    (st : State), R.rel (replayFrom h done st ts) (replayFrom k done st ts)
  | [], _, _ => R.pure _
  | t :: ts, done, st => by
    unfold replayFrom
    exact R.bind (step_related R same _ _ _ _) fun _ => replayFrom_related ts _ _

/-- A whole history under two related providers: every verdict and the last
state, as one value. -/
theorem replay_related (st : State) (ts : List Transaction) :
    R.rel (replay h st ts) (replay k st ts) :=
  replayFrom_related R same ts [] st

end Related

/-! ## Lengths -/

theorem child_pos (p : Profile) : 0 < (childRecord p).size := by
  rw [child_size]
  omega

/-- The payload lengths in the sizes of §7. -/
theorem sent_sizes (p : Profile) (k : Nat) :
    sent p k = if k = 0 then p.sizes.signature
      else (p.depth - 1 - k) * (68 + p.sizes.descriptor + p.sizes.xmss) + (68 + p.sizes.xmss) := by
  rw [sent, signature_size, child_size, message_size]

/-- Leaving out one more certificate makes the payload strictly shorter. -/
theorem sent_lt {p : Profile} {j k : Nat} (order : j < k) (inside : k < p.depth) :
    sent p k < sent p j := by
  have pos := child_pos p
  have step : (p.depth - 1 - k) * (childRecord p).size + (childRecord p).size ≤
      (p.depth - 1 - j) * (childRecord p).size := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have top : (p.depth - 1 - j) * (childRecord p).size ≤ (p.depth - 1) * (childRecord p).size :=
    Nat.mul_le_mul_right _ (by omega)
  unfold sent
  rw [if_neg (by omega : ¬ k = 0)]
  split
  · show _ < 1 + ((p.depth - 1) * (childRecord p).size + (messageRecord p).size)
    omega
  · omega

/-- **No framing.** Under a trusted profile the payload length tells how
many certificates were left out. -/
theorem sent_inj {p : Profile} {j k : Nat} (hj : j < p.depth) (hk : k < p.depth)
    (same : sent p j = sent p k) : j = k := by
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · have := sent_lt lt hk
    omega
  · exact eq
  · have := sent_lt gt hj
    omega

private theorem search_iff {p : Profile} {n k : Nat} :
    ∀ {bound}, bound ≤ p.depth → (search p n bound = some k ↔ k < bound ∧ sent p k = n) := by
  intro bound
  induction bound with
  | zero => simp [search]
  | succ b ih =>
    intro inside
    unfold search
    split
    · rename_i found
      constructor
      · intro h
        cases Option.some.inj h
        exact ⟨Nat.lt_succ_self _, found⟩
      · rintro ⟨hk, same⟩
        rw [sent_inj (by omega) (by omega) (found.trans same.symm)]
    · rename_i other
      rw [ih (by omega)]
      constructor
      · rintro ⟨hk, same⟩
        exact ⟨by omega, same⟩
      · rintro ⟨hk, same⟩
        refine ⟨?_, same⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | eq
        · exact lt
        · exact absurd (eq ▸ same) other

theorem omitted_iff {p : Profile} {n k : Nat} :
    omitted p n = some k ↔ k < p.depth ∧ sent p k = n :=
  search_iff (Nat.le_refl _)

/-- Profile `0x22`: the detached signature, one certificate reused, both reused. -/
theorem sent_example :
    (sent ⟨2, 2⟩ 0, sent ⟨2, 2⟩ 1, sent ⟨2, 2⟩ 2) = (28137, 18648, 9160) := by decide

/-- Profile `0x22`: the key and both certificates as sent, in bytes of chain state. -/
theorem state_example :
    (publicKey ⟨2, 2⟩).size + 2 * (childRecord ⟨2, 2⟩).size = 19373 := by decide

/-! ## Cutting and rebuilding -/

private theorem flatMap_put {α : Type} (c : Codec α) (xs : List α) :
    (xs.map c.put).flatMap id = xs.flatMap c.put := by
  rw [List.flatMap_map]
  rfl

/-- The typed reader and the cut agree: the certificates are the bytes of
the child records, in order. -/
theorem layout_signature {p : Profile} {bytes : Bytes} {s : Signature}
    (h : (signature p).decode bytes = some s) :
    (layout p).decode bytes =
      some (s.children.map (childRecord p).put, (messageRecord p).put s.message) := by
  obtain ⟨valid, rfl⟩ := Codec.encode_iff.mp (Codec.decode_iff.mp h)
  refine Codec.decode_iff.mpr (Codec.encode_iff.mpr ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩)
  · simpa using valid.1.1
  · intro c mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact (childRecord p).length (valid.1.2 x hx)
  · exact (messageRecord p).length valid.2
  · show [p.toByte] ++ (s.children.flatMap (childRecord p).put ++
        (messageRecord p).put s.message) =
      [p.toByte] ++ ((s.children.map (childRecord p).put).flatMap id ++
        (messageRecord p).put s.message)
    rw [flatMap_put]

/-- What a decoded layout says about the bytes. -/
private theorem layout_bytes {p : Profile} {sig : Bytes} {cs : List Bytes} {tail : Bytes}
    (shape : (layout p).decode sig = some (cs, tail)) :
    cs.length = p.depth - 1 ∧ (∀ c ∈ cs, c.length = (childRecord p).size) ∧
    tail.length = (messageRecord p).size ∧ sig = p.toByte :: (cs.flatten ++ tail) ∧
    sig.length = sent p 0 := by
  obtain ⟨valid, eq⟩ := Codec.encode_iff.mp (Codec.decode_iff.mp shape)
  refine ⟨valid.1.1, valid.1.2, valid.2, ?_, (Codec.accepted shape).2.2⟩
  rw [eq]
  show [p.toByte] ++ (cs.flatMap id ++ tail) = _
  rw [List.flatMap_id]
  rfl

/-- The certificates of a signature have the count and size of the profile. -/
theorem certificates_shape (p : Profile) (sig : Bytes) :
    certificates p sig = [] ∨ ((certificates p sig).length = p.depth - 1 ∧
      ∀ c ∈ certificates p sig, c.length = (childRecord p).size) := by
  unfold certificates
  cases shape : (layout p).decode sig with
  | none => exact .inl rfl
  | some parts =>
    rcases parts with ⟨cs, tail⟩
    have facts := layout_bytes shape
    exact .inr ⟨facts.1, facts.2.1⟩

private theorem flatten_length {size : Nat} :
    ∀ (xs : List Bytes), (∀ c ∈ xs, c.length = size) → xs.flatten.length = xs.length * size
  | [], _ => by simp
  | x :: xs, ok => by
    rw [List.flatten_cons, List.length_append, ok x (by simp),
      flatten_length xs fun c hc => ok c (by simp [hc]), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

private theorem drop_records {size : Nat} (tail : Bytes) :
    ∀ (cs : List Bytes) (k : Nat), (∀ c ∈ cs, c.length = size) → k ≤ cs.length →
      (cs.flatten ++ tail).drop (k * size) = (cs.drop k).flatten ++ tail := by
  intro cs
  induction cs with
  | nil =>
    intro k _ hk
    have : k = 0 := by simpa using hk
    subst this
    simp
  | cons c cs ih =>
    intro k sized hk
    cases k with
    | zero => simp
    | succ k =>
      have len : c.length = size := sized c (by simp)
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.flatten_cons, List.append_assoc,
        ← len, List.drop_left, len, List.drop_succ_cons]
      exact ih k (fun x hx => sized x (by simp [hx])) (by simpa using hk)

/-- Records of one size are told apart by their bytes: equal
concatenations have equal records. -/
private theorem records_prefix {size : Nat} {a b : Bytes} :
    ∀ (xs ys : List Bytes), (∀ x ∈ xs, x.length = size) → (∀ y ∈ ys, y.length = size) →
      xs.length ≤ ys.length → xs.flatten ++ a = ys.flatten ++ b →
      xs = ys.take xs.length ∧ a = (ys.drop xs.length).flatten ++ b := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ _ h
    exact ⟨rfl, by simpa using h⟩
  | cons x xs ih =>
    intro ys sx sy len h
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [List.flatten_cons, List.flatten_cons, List.append_assoc, List.append_assoc] at h
      obtain ⟨head, rest⟩ := List.append_inj h
        ((sx x (by simp)).trans (sy y (by simp)).symm)
      obtain ⟨same, left⟩ := ih ys (fun c hc => sx c (by simp [hc]))
        (fun c hc => sy c (by simp [hc])) (by simpa using len) rest
      refine ⟨?_, by simpa using left⟩
      rw [List.length_cons, List.take_succ_cons, head, ← same]

/-- The payload that the cut leaves, in records. -/
private theorem cut_records {p : Profile} {sig : Bytes} {cs : List Bytes} {tail : Bytes}
    (shape : (layout p).decode sig = some (cs, tail)) {k : Nat} (fits : k ≤ cs.length) :
    sig.drop (1 + k * (childRecord p).size) = (cs.drop k).flatten ++ tail := by
  obtain ⟨_, sized, _, bytes, _⟩ := layout_bytes shape
  rw [bytes, Nat.add_comm, List.drop_succ_cons]
  exact drop_records tail cs k sized fits

/-- **The cut is undone exactly.** Take a signature with the right layout
and leave out its first `k` certificates. With those same `k` certificates
held, the rebuilt bytes are the signature. -/
theorem rebuild_cut {p : Profile} {sig : Bytes} {parts : List Bytes × Bytes}
    (shape : (layout p).decode sig = some parts) {held : List Bytes} {k : Nat}
    (inside : k < p.depth) (same : held.take k = parts.1.take k) :
    rebuild p held (cut p k sig) = some sig := by
  rcases parts with ⟨cs, tail⟩
  have same : held.take k = cs.take k := same
  obtain ⟨count, sized, last, bytes, total⟩ := layout_bytes shape
  by_cases zero : k = 0
  · subst zero
    simp [rebuild, cut, total, omitted_iff.mpr ⟨inside, rfl⟩]
  · have fits : k ≤ cs.length := by omega
    have dropped := cut_records shape fits
    have rest : ((cs.drop k).flatten ++ tail).length = sent p k := by
      rw [List.length_append, flatten_length _ fun c hc => sized c (List.mem_of_mem_drop hc),
        List.length_drop, count, last]
      simp [sent, zero]
    have reused : (cs.take k).length = k ∧ ∀ c ∈ cs.take k, c.length = (childRecord p).size :=
      ⟨by rw [List.length_take]; omega, fun c hc => sized c (List.mem_of_mem_take hc)⟩
    simp only [rebuild, cut, if_neg zero, dropped, rest, omitted_iff.mpr ⟨inside, rfl⟩, same,
      if_pos reused]
    rw [bytes, ← List.append_assoc, ← List.flatten_append, List.take_append_drop]

/-- **Nothing else rebuilds it.** If the payload and the held certificates
rebuild a signature with the right layout, the payload is that signature
without its first `k` certificates, and the `k` certificates taken from
the chain are the signature's own, byte for byte. -/
theorem rebuild_exact {p : Profile} {held : List Bytes} {payload sig : Bytes}
    {parts : List Bytes × Bytes} (rebuilt : rebuild p held payload = some sig)
    (shape : (layout p).decode sig = some parts) :
    ∃ k, k < p.depth ∧ payload = cut p k sig ∧ held.take k = parts.1.take k := by
  rcases parts with ⟨cs, tail⟩
  obtain ⟨count, sized, _, bytes, _⟩ := layout_bytes shape
  unfold rebuild at rebuilt
  cases found : omitted p payload.length with
  | none => simp [found] at rebuilt
  | some k =>
    have inside := (omitted_iff.mp found).1
    simp only [found] at rebuilt
    by_cases zero : k = 0
    · rw [if_pos zero] at rebuilt
      cases Option.some.inj rebuilt
      exact ⟨0, by omega, by simp [cut], by simp⟩
    · rw [if_neg zero] at rebuilt
      split at rebuilt
      · rename_i reused
        have joined := (Option.some.inj rebuilt).trans bytes
        rw [List.cons.injEq] at joined
        have fits : (held.take k).length ≤ cs.length := by omega
        obtain ⟨same, left⟩ := records_prefix _ cs reused.2 sized fits joined.2
        rw [reused.1] at same left
        refine ⟨k, inside, ?_, same⟩
        rw [cut, if_neg zero, cut_records shape (by omega)]
        exact left
      · contradiction

/-- A payload rebuilds a given signature exactly when it is a cut of that
signature and the chain holds the certificates that were cut off. -/
theorem rebuild_iff {p : Profile} {held : List Bytes} {payload sig : Bytes}
    {parts : List Bytes × Bytes} (shape : (layout p).decode sig = some parts) :
    rebuild p held payload = some sig ↔
    ∃ k, k < p.depth ∧ payload = cut p k sig ∧ held.take k = parts.1.take k :=
  ⟨fun rebuilt => rebuild_exact rebuilt shape,
    fun ⟨_, inside, sent, same⟩ => sent ▸ rebuild_cut shape inside same⟩

/-- The digits of the certificates are the address without its last digit. -/
theorem certificates_path {p : Profile} {bytes : Bytes} {s : Signature}
    (h : (signature p).decode bytes = some s) :
    (certificates p bytes).map digit = s.address.dropLast := by
  have valid := (Codec.accepted h).1
  simp only [certificates, layout_signature h, Signature.address, List.dropLast_concat,
    List.map_map]
  refine List.map_congr_left fun c mem => ?_
  have position := (child_position (p := p) (valid.1.2 c mem)).1
  have front := List.take_left (be 4 c.position)
    (c.disclosure ++ ((descriptor p).put c.next ++ (xmssSignature p).put c.sig))
  rw [be_length] at front
  show value (((childRecord p).put c).take 4) = c.position
  have put : (childRecord p).put c = be 4 c.position ++
      (c.disclosure ++ ((descriptor p).put c.next ++ (xmssSignature p).put c.sig)) := rfl
  rw [put, front]
  exact value_be (Nat.lt_of_lt_of_le position p.width_le)

/-! ## Order of paths -/

theorem earlier_irrefl : ∀ P, earlier P P = false
  | [] => rfl
  | i :: P => by simp [earlier, earlier_irrefl P]

theorem earlier_asymm : ∀ (A B : List Nat), earlier A B = true → earlier B A = false
  | _, [], h => by simp [earlier] at h
  | [], _ :: _, _ => rfl
  | i :: A, j :: B, h => by
    simp only [earlier, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    simp only [earlier, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp,
      beq_iff_eq]
    rcases h with lt | ⟨eq, rest⟩
    · exact ⟨by omega, fun eq => by omega⟩
    · exact ⟨by omega, fun _ => earlier_asymm A B rest⟩

/-- "Not earlier" is transitive, so a run of steps cannot move a path back. -/
theorem not_earlier_trans : ∀ (A B C : List Nat),
    earlier B A = false → earlier C B = false → earlier C A = false
  | [], _, _, _, _ => by cases ‹List Nat› <;> rfl
  | _ :: _, [], _, ab, _ => by simp [earlier] at ab
  | _ :: _, _ :: _, [], _, bc => by simp [earlier] at bc
  | i :: A, j :: B, k :: C, ab, bc => by
    simp only [earlier, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp,
      beq_iff_eq] at ab bc ⊢
    refine ⟨by omega, fun same => ?_⟩
    have ji : j = i := by omega
    have kj : k = j := by omega
    exact not_earlier_trans A B C (ab.2 ji) (bc.2 kj)

/-! ## One step, with deterministic hashes -/

section Deterministic

variable (hashes : Hashes Id)

/-- The four ways a step ends. -/
theorem step_unpinned {st : State} (ctx M payload : Bytes)
    (hk : TrustedKey.decode st.key = none) : step hashes st ctx M payload = (none, st) := by
  simp only [step, hk]
  rfl

theorem step_unbuilt {st : State} {key : TrustedKey} {ctx M payload : Bytes}
    (hk : TrustedKey.decode st.key = some key)
    (hr : rebuild key.profile st.held payload = none) :
    step hashes st ctx M payload = (none, st) := by
  simp only [step, hk, hr]
  rfl

theorem step_invalid {st : State} {key : TrustedKey} {ctx M payload sig : Bytes}
    (hk : TrustedKey.decode st.key = some key)
    (hr : rebuild key.profile st.held payload = some sig)
    (hv : verify hashes st.key ctx M sig = none) :
    step hashes st ctx M payload = (none, st) := by
  simp only [step, hk, hr, Id.bind_eq, hv]
  rfl

theorem step_valid {st : State} {key : TrustedKey} {ctx M payload sig : Bytes}
    {address : List Nat} (hk : TrustedKey.decode st.key = some key)
    (hr : rebuild key.profile st.held payload = some sig)
    (hv : verify hashes st.key ctx M sig = some address) :
    step hashes st ctx M payload =
      (some ⟨address, sig⟩, adopt key.profile st address sig) := by
  simp only [step, hk, hr, Id.bind_eq, hv]
  rfl

/-- **Compact acceptance is detached acceptance.** A step accepts with an
address and a signature exactly when the pinned key decodes, the payload
and the held certificates rebuild that signature, and the unchanged
verifier accepts it at that address. -/
theorem step_iff {st : State} {ctx M payload : Bytes} {a : Accepted} :
    (step hashes st ctx M payload).1 = some a ↔
    ∃ key, TrustedKey.decode st.key = some key ∧
      rebuild key.profile st.held payload = some a.signature ∧
      verify hashes st.key ctx M a.signature = some a.address := by
  cases hk : TrustedKey.decode st.key with
  | none => simp [step_unpinned hashes ctx M payload hk]
  | some key =>
    simp only [Option.some.injEq, exists_eq_left']
    cases hr : rebuild key.profile st.held payload with
    | none => simp [step_unbuilt hashes hk hr]
    | some signature =>
      cases hv : verify hashes st.key ctx M signature with
      | none =>
        rw [step_invalid hashes hk hr hv]
        simp only [reduceCtorEq, Option.some.injEq, false_iff, not_and]
        rintro rfl
        simp [hv]
      | some address =>
        rw [step_valid hashes hk hr hv]
        simp only [Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, hv⟩
        · rintro ⟨rfl, found⟩
          rw [hv] at found
          cases a
          cases Option.some.inj found
          rfl

/-- The detached signature that a compact acceptance stands for. -/
theorem compact_detached {st : State} {ctx M payload : Bytes} {a : Accepted}
    (accepted : (step hashes st ctx M payload).1 = some a) :
    verify hashes st.key ctx M a.signature = some a.address :=
  let ⟨_, _, _, verified⟩ := (step_iff hashes).mp accepted
  verified

/-- The state after a step: the same one, or the same key with the
certificates of the signature just accepted, whose slot comes later. -/
theorem step_state (st : State) (ctx M payload : Bytes) :
    (step hashes st ctx M payload).2 = st ∨
    ∃ key a, TrustedKey.decode st.key = some key ∧
      (step hashes st ctx M payload).1 = some a ∧
      earlier st.path a.address.dropLast = true ∧
      (step hashes st ctx M payload).2 = ⟨st.key, certificates key.profile a.signature⟩ := by
  cases hk : TrustedKey.decode st.key with
  | none => exact .inl (by rw [step_unpinned hashes ctx M payload hk])
  | some key =>
    cases hr : rebuild key.profile st.held payload with
    | none => exact .inl (by rw [step_unbuilt hashes hk hr])
    | some signature =>
      cases hv : verify hashes st.key ctx M signature with
      | none => exact .inl (by rw [step_invalid hashes hk hr hv])
      | some address =>
        rw [step_valid hashes hk hr hv]
        by_cases later : earlier st.path address.dropLast = true
        · exact .inr ⟨key, ⟨address, signature⟩, rfl, rfl, later, by simp [adopt, later]⟩
        · exact .inl (by simp [adopt, later])

/-- An accepted signature whose slot is later than the held one is adopted. -/
theorem step_adopts {st : State} {key : TrustedKey} {ctx M payload : Bytes} {a : Accepted}
    (pinned : TrustedKey.decode st.key = some key)
    (accepted : (step hashes st ctx M payload).1 = some a)
    (later : earlier st.path a.address.dropLast = true) :
    (step hashes st ctx M payload).2 = ⟨st.key, certificates key.profile a.signature⟩ := by
  obtain ⟨key', hk, hr, hv⟩ := (step_iff hashes).mp accepted
  cases Option.some.inj (pinned.symm.trans hk)
  rw [step_valid hashes hk hr hv]
  simp [adopt, later]

/-- The next state depends on the accepted signature, not on how it was cut. -/
theorem step_next {st : State} {key : TrustedKey} {ctx M payload : Bytes} {a : Accepted}
    (pinned : TrustedKey.decode st.key = some key)
    (accepted : (step hashes st ctx M payload).1 = some a) :
    (step hashes st ctx M payload).2 = adopt key.profile st a.address a.signature := by
  obtain ⟨key', hk, hr, hv⟩ := (step_iff hashes).mp accepted
  cases Option.some.inj (pinned.symm.trans hk)
  rw [step_valid hashes hk hr hv]

/-- **A refused payload changes nothing.** -/
theorem step_refused {st : State} {ctx M payload : Bytes}
    (refused : (step hashes st ctx M payload).1 = none) :
    (step hashes st ctx M payload).2 = st := by
  rcases step_state hashes st ctx M payload with same | ⟨_, _, _, accepted, _⟩
  · exact same
  · rw [refused] at accepted
    contradiction

/-- The pinned key never changes. -/
theorem step_key (st : State) (ctx M payload : Bytes) :
    (step hashes st ctx M payload).2.key = st.key := by
  rcases step_state hashes st ctx M payload with same | ⟨_, _, _, _, _, next⟩
  · rw [same]
  · rw [next]

/-- The digits of the certificates of an accepted signature are its
address without the last digit. -/
theorem accepted_path {publicKey ctx M sig : Bytes} {address : List Nat} {key : TrustedKey}
    (pinned : TrustedKey.decode publicKey = some key)
    (accepted : verify hashes publicKey ctx M sig = some address) :
    (certificates key.profile sig).map digit = address.dropLast := by
  obtain ⟨key', s, _, hk, hs, _, _, rfl⟩ := (verify_iff hashes).mp accepted
  cases Option.some.inj (pinned.symm.trans hk)
  exact certificates_path hs

/-- **The held path never moves back.** -/
theorem step_forward (st : State) (ctx M payload : Bytes) :
    earlier (step hashes st ctx M payload).2.path st.path = false := by
  rcases step_state hashes st ctx M payload with same | ⟨key, a, pinned, accepted, later, next⟩
  · rw [same]
    exact earlier_irrefl _
  · rw [next]
    show earlier ((certificates key.profile a.signature).map digit) st.path = false
    rw [accepted_path hashes pinned (compact_detached hashes accepted)]
    exact earlier_asymm _ _ later

/-- **The detached signature needs no state.** A payload of full length
is judged as the offline verifier judges it, whatever the chain holds. -/
theorem step_detached {st : State} {key : TrustedKey} {ctx M sig : Bytes}
    (pinned : TrustedKey.decode st.key = some key)
    (full : sig.length = (signature key.profile).size) :
    (step hashes st ctx M sig).1 =
      (verify hashes st.key ctx M sig).map fun address => ⟨address, sig⟩ := by
  have whole : rebuild key.profile st.held sig = some sig := by
    simp [rebuild, omitted_iff.mpr ⟨Nat.succ_pos _, full.symm⟩]
  cases hv : verify hashes st.key ctx M sig with
  | none => rw [step_invalid hashes pinned whole hv]; rfl
  | some address => rw [step_valid hashes pinned whole hv]; rfl

/-- **An accepted payload is a cut of a valid signature.** A step accepts
with a signature exactly when the offline verifier accepts that signature,
the payload is that signature without its first `k` certificates, and
those `k` certificates are the first `k` that the chain holds. -/
theorem accepted_iff {st : State} {ctx M payload : Bytes} {a : Accepted} :
    (step hashes st ctx M payload).1 = some a ↔
    ∃ key k, TrustedKey.decode st.key = some key ∧ k < key.profile.depth ∧
      payload = cut key.profile k a.signature ∧
      st.held.take k = (certificates key.profile a.signature).take k ∧
      verify hashes st.key ctx M a.signature = some a.address := by
  rw [step_iff]
  constructor
  · rintro ⟨key, pinned, rebuilt, accepted⟩
    obtain ⟨key', s, _, hk, hs, _, _, _⟩ := (verify_iff hashes).mp accepted
    cases Option.some.inj (pinned.symm.trans hk)
    have shape := layout_signature hs
    obtain ⟨k, inside, sent, same⟩ := rebuild_exact rebuilt shape
    exact ⟨key, k, pinned, inside, sent, by simpa [certificates, shape] using same, accepted⟩
  · rintro ⟨key, k, pinned, inside, sent, same, accepted⟩
    obtain ⟨key', s, _, hk, hs, _, _, _⟩ := (verify_iff hashes).mp accepted
    cases Option.some.inj (pinned.symm.trans hk)
    have shape := layout_signature hs
    exact ⟨key, pinned, (rebuild_iff shape).mpr
      ⟨k, inside, sent, by simpa [certificates, shape] using same⟩, accepted⟩

/-- **Every valid signature can be sent short.** If the offline verifier
accepts a signature and the chain holds its first `k` certificates, the
payload without the first `j ≤ k` of them is accepted at the same address
and rebuilds the same bytes. Leaving out fewer is always safe. -/
theorem step_cut {st : State} {key : TrustedKey} {ctx M sig : Bytes} {address : List Nat}
    {k j : Nat} (pinned : TrustedKey.decode st.key = some key)
    (accepted : verify hashes st.key ctx M sig = some address) (inside : k < key.profile.depth)
    (same : st.held.take k = (certificates key.profile sig).take k) (fewer : j ≤ k) :
    (step hashes st ctx M (cut key.profile j sig)).1 = some ⟨address, sig⟩ := by
  have shorter := congrArg (List.take j) same
  rw [List.take_take, List.take_take, Nat.min_eq_left fewer] at shorter
  exact (accepted_iff hashes).mpr ⟨key, j, pinned, by omega, rfl, shorter, accepted⟩

/-! ## A whole history -/

theorem replay_nil (st : State) : replay hashes st [] = ([], st) := rfl

private theorem replayFrom_cons (done : List (Option Accepted)) (st : State) (t : Transaction)
    (ts : List Transaction) :
    replayFrom hashes done st (t :: ts) =
      replayFrom hashes ((step hashes st t.context t.message t.payload).1 :: done)
        (step hashes st t.context t.message t.payload).2 ts := rfl

/-- The verdicts carried along come out in front, in order. -/
private theorem replayFrom_eq : ∀ (ts : List Transaction) (done : List (Option Accepted))
    (st : State),
    replayFrom hashes done st ts =
      (done.reverse ++ (replay hashes st ts).1, (replay hashes st ts).2)
  | [], done, st => by simp [replay, replayFrom]
  | t :: ts, done, st => by
    have first : replay hashes st (t :: ts) =
        replayFrom hashes [(step hashes st t.context t.message t.payload).1]
          (step hashes st t.context t.message t.payload).2 ts := rfl
    rw [replayFrom_cons, replayFrom_eq ts, first, replayFrom_eq ts]
    simp

/-- A replay is one step, then the replay of the rest from the state it returns. -/
theorem replay_cons (st : State) (t : Transaction) (ts : List Transaction) :
    replay hashes st (t :: ts) =
      ((step hashes st t.context t.message t.payload).1 ::
          (replay hashes (step hashes st t.context t.message t.payload).2 ts).1,
        (replay hashes (step hashes st t.context t.message t.payload).2 ts).2) := by
  rw [show replay hashes st (t :: ts) =
    replayFrom hashes [(step hashes st t.context t.message t.payload).1]
      (step hashes st t.context t.message t.payload).2 ts from rfl, replayFrom_eq]
  rfl

/-- A refused transaction can be dropped from a replay. -/
theorem replay_refused {st : State} {t : Transaction} (ts : List Transaction)
    (refused : (step hashes st t.context t.message t.payload).1 = none) :
    replay hashes st (t :: ts) = (none :: (replay hashes st ts).1, (replay hashes st ts).2) := by
  rw [replay_cons, step_refused hashes refused, refused]

theorem replay_key : ∀ (ts : List Transaction) (st : State),
    (replay hashes st ts).2.key = st.key
  | [], _ => rfl
  | t :: ts, st => by rw [replay_cons, replay_key ts, step_key]

/-- **A reader recovers every detached signature.** Each signature that a
replay returns is accepted by the offline verifier, under the pinned key,
for the context and message of its transaction, at the returned address. -/
theorem replay_detached : ∀ (ts : List Transaction) (st : State) (a : Accepted),
    some a ∈ (replay hashes st ts).1 →
    ∃ t ∈ ts, verify hashes st.key t.context t.message a.signature = some a.address
  | [], _, _, h => by simp [replay_nil] at h
  | t :: ts, st, a, h => by
    rw [replay_cons, List.mem_cons] at h
    rcases h with here | later
    · exact ⟨t, by simp, compact_detached hashes here.symm⟩
    · obtain ⟨t', mem, verified⟩ := replay_detached ts _ a later
      rw [step_key] at verified
      exact ⟨t', by simp [mem], verified⟩

/-- **Two histories in a row.** Replaying them together is replaying the
first and going on with the second from the state the first ends in. So a
checkpoint is sound: a reader that starts from the state at a block gets
the verdicts and the final state of a reader that started earlier. -/
theorem replay_append : ∀ (ts us : List Transaction) (st : State),
    replay hashes st (ts ++ us) =
      ((replay hashes st ts).1 ++ (replay hashes (replay hashes st ts).2 us).1,
        (replay hashes (replay hashes st ts).2 us).2)
  | [], _, _ => rfl
  | t :: ts, us, st => by
    rw [List.cons_append, replay_cons, replay_append ts us, replay_cons]
    rfl

/-- One verdict for each transaction. -/
theorem replay_length : ∀ (ts : List Transaction) (st : State),
    (replay hashes st ts).1.length = ts.length
  | [], _ => rfl
  | t :: ts, st => by rw [replay_cons, List.length_cons, replay_length ts, List.length_cons]

/-- **The verdict at an index is the verdict on the transaction at that
index**: what `step` answers from the state after the transactions before
it. -/
theorem replay_index (st : State) (before : List Transaction) (t : Transaction)
    (after : List Transaction) :
    (replay hashes st (before ++ t :: after)).1[before.length]? =
      some (step hashes (replay hashes st before).2 t.context t.message t.payload).1 := by
  rw [replay_append, replay_cons,
    List.getElem?_append_right (by rw [replay_length]; exact Nat.le_refl _), replay_length,
    Nat.sub_self]
  simp

/-- **Each signature belongs to its own transaction.** The signature a
replay returns at an index is accepted by the offline verifier, under the
pinned key, for the context and message of the transaction at that index,
at the returned address. -/
theorem replay_attributed {st : State} {before : List Transaction} {t : Transaction}
    {after : List Transaction} {a : Accepted}
    (returned : (replay hashes st (before ++ t :: after)).1[before.length]? = some (some a)) :
    verify hashes st.key t.context t.message a.signature = some a.address := by
  rw [replay_index] at returned
  have detached := compact_detached hashes (Option.some.inj returned)
  rwa [replay_key] at detached

/-- What the held certificates are, given the signatures accepted so far:
the certificates of one of them, on a path that none of them is later than. -/
structure Tracks (p : Profile) (accepted : List Accepted) (st : State) : Prop where
  source : st.held = [] ∨ ∃ a ∈ accepted,
    st.held = certificates p a.signature ∧ st.path = a.address.dropLast
  latest : ∀ a ∈ accepted, earlier st.path a.address.dropLast = false

theorem Tracks.init (p : Profile) (key : Bytes) : Tracks p [] (State.init key) :=
  ⟨.inl rfl, fun _ h => by simp at h⟩

/-- One step keeps the invariant, with the new signature added when there is one. -/
theorem step_tracks {key : TrustedKey} {accepted : List Accepted} {st : State}
    (pinned : TrustedKey.decode st.key = some key) (t : Tracks key.profile accepted st)
    (ctx M payload : Bytes) :
    Tracks key.profile (accepted ++ (step hashes st ctx M payload).1.toList)
      (step hashes st ctx M payload).2 := by
  cases out : (step hashes st ctx M payload).1 with
  | none =>
    rw [step_refused hashes out]
    simpa using t
  | some a =>
    have path := accepted_path hashes pinned (compact_detached hashes out)
    by_cases later : earlier st.path a.address.dropLast = true
    · rw [step_adopts hashes pinned out later]
      have here : State.path ⟨st.key, certificates key.profile a.signature⟩ =
          a.address.dropLast := path
      refine ⟨.inr ⟨a, by simp, rfl, here⟩, ?_⟩
      intro b mem
      rw [here]
      simp only [Option.toList, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact not_earlier_trans _ _ _ (t.latest b old) (earlier_asymm _ _ later)
      · exact earlier_irrefl _
    · have same : (step hashes st ctx M payload).2 = st := by
        rcases step_state hashes st ctx M payload with same | ⟨_, a', _, out', later', _⟩
        · exact same
        · rw [out] at out'
          cases Option.some.inj out'
          exact absurd later' later
      rw [same]
      refine ⟨?_, ?_⟩
      · rcases t.source with empty | ⟨b, mem, facts⟩
        · exact .inl empty
        · exact .inr ⟨b, by simp [mem], facts⟩
      · intro b mem
        simp only [Option.toList, List.mem_append, List.mem_singleton] at mem
        rcases mem with old | rfl
        · exact t.latest b old
        · simpa using later

/-- **The held certificates come from this history.** After any replay
from an empty state, the chain holds no certificate, or exactly those of a
signature accepted in this replay. No accepted signature has a later slot. -/
theorem replay_tracks {key : TrustedKey} : ∀ (ts : List Transaction) (st : State)
    (accepted : List Accepted), TrustedKey.decode st.key = some key →
    Tracks key.profile accepted st →
    Tracks key.profile (accepted ++ (replay hashes st ts).1.filterMap id)
      (replay hashes st ts).2
  | [], _, _, _, t => by simpa [replay_nil] using t
  | tx :: ts, st, accepted, pinned, t => by
    have next := replay_tracks ts _ _ (by rw [step_key]; exact pinned)
      (step_tracks hashes pinned t tx.context tx.message tx.payload)
    rw [replay_cons]
    cases out : (step hashes st tx.context tx.message tx.payload).1 with
    | none => simpa [out] using next
    | some a => simpa [out] using next

/-- The same from a root's first transaction: the pinned key and no certificate. -/
theorem replay_init {bytes : Bytes} {key : TrustedKey}
    (pinned : TrustedKey.decode bytes = some key) (ts : List Transaction) :
    Tracks key.profile ((replay hashes (State.init bytes) ts).1.filterMap id)
      (replay hashes (State.init bytes) ts).2 := by
  simpa using replay_tracks hashes ts (State.init bytes) [] pinned (Tracks.init _ _)

/-- **A replay never moves the held path back.** -/
theorem replay_forward : ∀ (ts : List Transaction) (st : State),
    earlier (replay hashes st ts).2.path st.path = false
  | [], st => earlier_irrefl _
  | t :: ts, st => by
    rw [replay_cons]
    exact not_earlier_trans _ _ _ (step_forward hashes st t.context t.message t.payload)
      (replay_forward ts _)

end Deterministic

/-- **Accepted payloads are authentic.** Pin the key bytes of a signer and
take any of its signing traces. If a step accepts, the signer entered XMSS
for this exact context and message at the returned address, or one record
of the rebuilt signature is a forgery, as in `verify_authentic`. -/
theorem compact_authentic (sha512 : Bytes → Signing.Fixed 64) (p : Profile)
    (mat : Signing.Material) (t : Signing.Trace) {held : List Bytes} {ctx M payload : Bytes}
    {a : Accepted}
    (accepted : (step (ofPure sha512 mat.rootHash) ⟨Signing.publicKey p mat, held⟩
      ctx M payload).1 = some a) :
    ∃ sig, (Wire.signature p).decode a.signature = some sig ∧ a.address = sig.address ∧
      ((⟨a.address, some ⟨ctx, M⟩⟩ ∈ Signing.calls p t ∧ a.address.length = p.depth) ∨
        ForgedIn (scheme (ofPure sha512 mat.rootHash) p (instanceOf mat))
          (Signing.honest p mat t) []
          (sig.children.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
          (msgRec (ofPure sha512 mat.rootHash) p (instanceOf mat) sig.message) ctx M) :=
  verify_authentic sha512 p mat t (compact_detached _ accepted)

/-- **Every certificate of an accepted payload carries what the signer
signed**, whatever bytes the chain held. If a step accepts, each parent
certificate of the rebuilt signature, the reused ones included, names a
child invocation in the signer's log at the path it opens, with the
signer's own disclosure and descriptor. Otherwise one record of the
rebuilt signature is a forgery, as in `verify_certified`. -/
theorem compact_certified (sha512 : Bytes → Signing.Fixed 64) (p : Profile)
    (mat : Signing.Material) (t : Signing.Trace) {held : List Bytes} {ctx M payload : Bytes}
    {a : Accepted}
    (accepted : (step (ofPure sha512 mat.rootHash) ⟨Signing.publicKey p mat, held⟩
      ctx M payload).1 = some a) :
    ∃ sig, (Wire.signature p).decode a.signature = some sig ∧ a.address = sig.address ∧
      ((∀ (before : List Child) (c : Child) (after : List Child),
          sig.children = before ++ c :: after →
          ⟨before.map (·.position) ++ [c.position], none⟩ ∈ Signing.calls p t ∧
            c.disclosure = Signing.disclosure mat (before.map (·.position)) c.position ∧
            (descriptor p).put c.next =
              Signing.desc p mat (before.map (·.position) ++ [c.position])) ∨
        ForgedIn (scheme (ofPure sha512 mat.rootHash) p (instanceOf mat))
          (Signing.honest p mat t) []
          (sig.children.map (childRec (ofPure sha512 mat.rootHash) p (instanceOf mat)))
          (msgRec (ofPure sha512 mat.rootHash) p (instanceOf mat) sig.message) ctx M) :=
  verify_certified sha512 p mat t (compact_detached _ accepted)

/-- **A failure of the verifier is a failure of the step.** With a provider
that can fail: if the verifier fails on the rebuilt signature, the whole
step fails. There is no verdict and no state to store. When the verifier
fails, and that it answers nothing else, is in `Failure.lean`. -/
theorem step_failed (hashes : Hashes Option) {st : State} {key : TrustedKey}
    {ctx M payload signature : Bytes}
    (pinned : TrustedKey.decode st.key = some key)
    (rebuilt : rebuild key.profile st.held payload = some signature)
    (failed : verify hashes st.key ctx M signature = none) :
    step hashes st ctx M payload = none := by
  simp [step, pinned, rebuilt, failed]

end Cylor.Crypto.V3.Compact
