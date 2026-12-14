/-
Spec §§4–5. Assemble the public descriptors and signing inputs for one
root. Key generation, hash computation and the chain values are parameters.
The request and the opaque result of XMSS cannot select a descriptor.
-/
import Cylor.SigningTrace
import Cylor.Unforgeable

namespace Cylor.Signing

open Allocator Wire

abbrev Fixed (n : Nat) := { x : Bytes // x.length = n }

structure Material where
  instanceId : Fixed 64
  z : List Nat → Nat → Fixed 64
  key : List Nat → Nat → Fixed 132
  rootHash : Bytes → Fixed 64

private theorem fits64 (x : Fixed 64) : Fits x.val := by
  unfold Fits
  rw [x.property]
  decide

private def blocks (m : Material) (P : List Nat) (n : Nat) :=
  (List.range n).flatMap fun j => (m.key P j).val

private theorem blocks_length (m P n) : (blocks m P n).length = 132 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold blocks at *
    simp [List.range_succ, ih, (m.key P n).property, Nat.mul_succ]

def desc (p : Profile) (m : Material) (P : List Nat) : Bytes :=
  (m.z P 0).val ++ blocks m P (keys p.width)

theorem desc_length (p m P) : (desc p m P).length = p.sizes.descriptor := by
  simp [desc, (m.z P 0).property, blocks_length, Profile.sizes, descLen]

/-- Block j starts at byte 64 + 132*j in this slot's descriptor. -/
theorem desc_block {p : Profile} (m : Material) (P : List Nat) {j}
    (bound : j < keys p.width) :
    ∃ pre post, desc p m P = pre ++ (m.key P j).val ++ post ∧ pre.length = 64 + 132 * j := by
  refine ⟨(m.z P 0).val ++ blocks m P j, ?_, ?_, ?_⟩
  · exact ((List.range (keys p.width - (j + 1))).map (fun k => j + 1 + k)).flatMap
      (fun k => (m.key P k).val)
  · unfold desc blocks
    conv => lhs; rw [← Nat.add_sub_of_le bound, List.range_add, List.range_succ j]
    simp [List.append_assoc]
  · simp [(m.z P 0).property, blocks_length]

theorem desc_fits (p : Profile) (m P) : Fits (desc p m P) := by
  unfold Fits
  rw [desc_length]
  change 64 + 132 * keys (width p.low.val) < 256 ^ 8
  have := (packing_ok p.low.val p.low.isLt).2.2.2.2
  omega

def publicKey (p : Profile) (m : Material) : Bytes :=
  be 4 3 ++ [p.toByte] ++ m.instanceId.val ++ desc p m []

theorem publicKey_length (p m) : (publicKey p m).length = p.sizes.publicKey := by
  simp [publicKey, be_length, m.instanceId.property, desc_length, Profile.sizes, pkLen]
  omega

/-- ASCII "root". -/
def rootLabel : Bytes := [114, 111, 111, 116]

def root (p : Profile) (m : Material) : Bytes :=
  (m.rootHash (F rootLabel [publicKey p m])).val

theorem root_frame (p m) :
    encodeFrame rootLabel [publicKey p m] = some (F rootLabel [publicKey p m]) := by
  have pk : Fits (publicKey p m) := by
    unfold Fits
    rw [publicKey_length]
    change 69 + (64 + 132 * keys (width p.low.val)) < 256 ^ 8
    have := (packing_ok p.low.val p.low.isLt).2.2.2.2
    omega
  have label : Fits rootLabel := by decide
  simp [encodeFrame, pk, label]

def disclosure (m : Material) (P : List Nat) (i : Nat) : Bytes := (m.z P (i + 1)).val

theorem disclosure_fits (m P i) : Fits (disclosure m P i) := fits64 (m.z P (i + 1))

/-- Entry into XMSS fixes both the physical key and the framed bytes. -/
structure Entry where
  call : Call
  input : Bytes
  deriving DecidableEq, Repr

def Entry.physical (p : Profile) (e : Entry) := Allocator.physical (leaves p) e.call.address

def payload (p : Profile) (m : Material) (P : List Nat) (i : Nat) (doc : Option Request) :=
  let r := disclosure m P i
  match doc with
  | none => childInput (root p m) P i r (desc p m (P ++ [i]))
  | some req => msgInput (root p m) P i r req.context req.message

def prepare (p : Profile) (m : Material) (q : Call) : Entry :=
  ⟨q, payload p m q.address.dropLast (q.address.getLastD 0) q.document⟩

def log (p : Profile) (m : Material) (t : Trace) := (calls p t).map (prepare p m)

theorem log_calls (p m t) : (log p m t).map Entry.call = calls p t := by
  simp [log, List.map_map, Function.comp_def, prepare]

theorem physical_once (p m t) : ((log p m t).map (Entry.physical p)).Nodup := by
  rw [log, List.map_map]
  exact profile_once p.high p.low t.events

theorem entry_iff {p m t P i doc input} :
    ⟨⟨P ++ [i], doc⟩, input⟩ ∈ log p m t ↔
    ⟨P ++ [i], doc⟩ ∈ calls p t ∧ input = payload p m P i doc := by
  rw [log, List.mem_map]
  constructor
  · rintro ⟨q, mem, eq⟩
    have same : q = ⟨P ++ [i], doc⟩ := congrArg Entry.call eq
    subst q
    exact ⟨mem, by simpa [prepare, List.getLastD_concat] using (congrArg Entry.input eq).symm⟩
  · rintro ⟨mem, rfl⟩
    exact ⟨_, mem, by simp [prepare, List.getLastD_concat]⟩

/-- The checked encoders succeed and the wire reader recovers every field.
A certificate names the exact child descriptor. Only a bottom invocation
can carry the context and message. -/
theorem framing {p m t P i doc input}
    (mem : ⟨⟨P ++ [i], doc⟩, input⟩ ∈ log p m t) :
    let R := root p m
    let r := disclosure m P i
    p.encodePath P.length P = some (pathEnc P) ∧
    encodeUInt .u32 i = some (be 4 i) ∧
    match doc with
    | none => P.length + 1 < p.depth ∧
        decodeFrame input = some (lblChild, [R, pathEnc P, be 4 i, r, desc p m (P ++ [i])])
    | some req => P.length + 1 = p.depth ∧
        decodeFrame input = some (lblMessage, [R, pathEnc P, be 4 i, r, req.context, req.message]) := by
  obtain ⟨call, rfl⟩ := entry_iff.mp mem
  have pos := position call
  have depth := pos.depth
  have digit := Nat.lt_of_lt_of_le pos.digit p.width_le
  have path := pathEnc_fits (P := P) (Nat.le_trans (by omega : P.length ≤ p.depth) p.high.isLt)
  have R : Fits (root p m) := fits64 (m.rootHash _)
  have r := disclosure_fits m P i
  refine ⟨by simpa [Profile.encodePath, show P.length ≤ p.depth by omega] using pos.path,
    by simp [encodeUInt, UIntSize.bytes, digit], ?_⟩
  have kind := pos.bottom
  cases doc with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at kind
    refine ⟨by omega, frame_iff.mpr ?_⟩
    simp [encodeFrame, payload, childInput, lblChild_fits, R, path, be4_fits, r, desc_fits]
  | some req =>
    obtain ⟨_, ctx, msg⟩ := reserved_request call
    refine ⟨kind.mp rfl, frame_iff.mpr ?_⟩
    simp [encodeFrame, payload, msgInput, lblMessage_fits, R, path, be4_fits, r, ctx, msg]

/-- The slot, key and leaf used by each invocation have a concrete
interpretation in the descriptor, including a partial final block. -/
theorem packed {p m t e} (mem : e ∈ log p m t) :
    let (P, j, q) := e.physical p
    j < keys p.width ∧ q < leaves p ∧
    ∃ pre post, desc p m P = pre ++ (m.key P j).val ++ post ∧ pre.length = 64 + 132 * j := by
  have call : e.call ∈ calls p t := by
    rw [← log_calls p m t]
    exact List.mem_map_of_mem Entry.call mem
  obtain ⟨P, i, eq⟩ := split_call call
  rcases e with ⟨⟨a, doc⟩, input⟩
  change a = P ++ [i] at eq
  subst a
  have pos := position call
  simp only [Entry.physical, Allocator.physical, List.dropLast_concat, List.getLastD_concat]
  exact ⟨pos.block, pos.leaf, desc_block m P pos.block⟩

/-- Compute the arguments for an invocation from the pre-call state alone.
This observation grants no permission to sign or to repeat a reservation. -/
def pending (p : Profile) (m : Material) (s : State) (epoch : Nat) : Option Entry :=
  if epoch ≠ s.epoch then none else
  match s.phase with
  | .reserved plan req => some (prepare p m (plan.call req))
  | _ => none

private theorem invokes_iff {p m s event entry} :
    (∃ q, (step (profile p.high p.low) s event).2 = .invoked q ∧ prepare p m q = entry) ↔
      (∃ result, event.command = .invoke result) ∧ pending p m s event.epoch = some entry := by
  by_cases stale : event.epoch ≠ s.epoch
  · simp [stale_refused stale, pending, stale]
  cases cmd : event.command <;> cases ph : s.phase <;> simp [step, pending, stale, cmd, ph]
  · split <;> simp
  · split <;> simp

/-- The log contains exactly the arguments computed at the moment XMSS
was called. Changing the opaque result or losing it cannot change them. -/
theorem log_iff {p m t entry} :
    entry ∈ log p m t ↔
    ∃ pre n result post, t.events = pre ++ ⟨n, .invoke result⟩ :: post ∧
      pending p m (run (profile p.high p.low) initial pre).1 n = some entry := by
  rw [log, List.mem_map]
  constructor
  · rintro ⟨q, call, same⟩
    obtain ⟨pre, ⟨n, cmd⟩, post, eq, invoked⟩ := invocation_iff.mp call
    obtain ⟨⟨result, h⟩, args⟩ := invokes_iff.mp ⟨q, invoked, same⟩
    change cmd = .invoke result at h
    subst cmd
    exact ⟨pre, n, result, post, eq, args⟩
  · rintro ⟨pre, n, result, post, eq, args⟩
    obtain ⟨q, invoked, same⟩ := (invokes_iff (event := ⟨n, .invoke result⟩)).mpr
      ⟨⟨result, rfl⟩, args⟩
    exact ⟨q, invocation_iff.mpr ⟨pre, _, post, eq, invoked⟩, same⟩

end Cylor.Signing
