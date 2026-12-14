/-
Construct Honest from the complete observation of a reachable execution.
The list is evidence for the proof. A signer need not persist this list.
-/
import Cylor.SigningInputs

namespace Cylor.Signing

open Allocator Wire

private def lookup (a : List Nat) : List Entry → Option Bytes
  | [] => none
  | e :: es => if e.call.address = a then some e.input else lookup a es

/-- Address uniqueness makes the lookup lossless in both directions.
No earlier entry can hide a later one. -/
private theorem lookup_iff {es : List Entry} {a input}
    (once : (es.map (fun e => e.call.address)).Nodup) :
    lookup a es = some input ↔ ∃ doc, (⟨⟨a, doc⟩, input⟩ : Entry) ∈ es := by
  induction es with
  | nil => simp [lookup]
  | cons e es ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp once
    rcases e with ⟨⟨addr, doc⟩, bytes⟩
    simp only [lookup, List.mem_cons, Entry.mk.injEq, Call.mk.injEq]
    by_cases eq : addr = a
    · subst addr
      simp only [if_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨doc, Or.inl ⟨⟨trivial, rfl⟩, rfl⟩⟩
      · rintro ⟨d, ⟨_, same⟩ | mem⟩
        · exact same.symm
        · exact absurd (List.mem_map_of_mem (fun e : Entry => e.call.address) mem) absent
    · simp [eq, Ne.symm eq, ih tail]

def signed (p : Profile) (m : Material) (t : Trace) : List Nat → Nat → Option Bytes :=
  let entries := log p m t
  fun P i => lookup (P ++ [i]) entries

theorem signed_iff {p m t P i input} :
    signed p m t P i = some input ↔
    ∃ doc, ⟨⟨P ++ [i], doc⟩, input⟩ ∈ log p m t := by
  apply lookup_iff
  have once := addresses_once p t
  rw [← log_calls p m t, List.map_map] at once
  exact once

/-- In particular even an interrupted call contributes its exact input. -/
theorem signed_call {p t P i doc} (m : Material) (mem : ⟨P ++ [i], doc⟩ ∈ calls p t) :
    signed p m t P i = some (payload p m P i doc) :=
  signed_iff.mpr ⟨doc, entry_iff.mpr ⟨mem, rfl⟩⟩

theorem discipline (p m t P i input) (h : signed p m t P i = some input) :
    i < 256 ^ 4 ∧
    ((∃ r, Fits r ∧ input = childInput (root p m) P i r (desc p m (P ++ [i]))) ∨
     (∃ r ctx M, Fits r ∧ Fits ctx ∧ Fits M ∧ input = msgInput (root p m) P i r ctx M)) := by
  obtain ⟨doc, mem⟩ := signed_iff.mp h
  obtain ⟨call, rfl⟩ := entry_iff.mp mem
  refine ⟨Nat.lt_of_lt_of_le (position call).digit p.width_le, ?_⟩
  cases doc with
  | none => exact .inl ⟨_, disclosure_fits m P i, rfl⟩
  | some req =>
    obtain ⟨_, ctx, msg⟩ := reserved_request call
    exact .inr ⟨_, _, _, disclosure_fits m P i, ctx, msg, rfl⟩

/-- No honesty, uniqueness, reachability or delivery assumption. -/
def honest (p : Profile) (m : Material) (t : Trace) : Honest where
  R := root p m
  desc := desc p m
  signed := signed p m t
  desc_fits := desc_fits p m
  discipline := discipline p m t

/-- Recover the reserved request from an exact framed message. Both
directions count entry into XMSS, regardless of delivery. -/
theorem message_iff {p m t P i r ctx M} (hr : Fits r) (hc : Fits ctx) (hM : Fits M) :
    (honest p m t).signed P i = some (msgInput (root p m) P i r ctx M) ↔
    ⟨P ++ [i], some ⟨ctx, M⟩⟩ ∈ calls p t ∧ r = disclosure m P i := by
  constructor
  · intro h
    obtain ⟨doc, mem⟩ := signed_iff.mp h
    obtain ⟨call, eq⟩ := entry_iff.mp mem
    cases doc with
    | none => exact absurd eq.symm label_ne
    | some req =>
      obtain ⟨_, hc', hM'⟩ := reserved_request call
      obtain ⟨rfl, rfl, rfl⟩ := msgInput_inj hr hc hM (disclosure_fits m P i) hc' hM' eq
      exact ⟨call, rfl⟩
  · rintro ⟨call, rfl⟩
    exact signed_call m call

/-- Every bounded child frame in the log contains exactly the parent
disclosure and the descriptor built at the next path. -/
theorem certificate_iff {p m t P i r D} (hr : Fits r) (hD : Fits D) :
    (honest p m t).signed P i = some (childInput (root p m) P i r D) ↔
    ⟨P ++ [i], none⟩ ∈ calls p t ∧ r = disclosure m P i ∧ D = desc p m (P ++ [i]) := by
  constructor
  · intro h
    obtain ⟨doc, mem⟩ := signed_iff.mp h
    obtain ⟨call, eq⟩ := entry_iff.mp mem
    cases doc with
    | some => exact absurd eq label_ne
    | none =>
      have rest := (F_third (xs := [r, D]) (ys := [disclosure m P i, desc p m (P ++ [i])])
        rfl (be4_fits i) (be4_fits i) eq).2
      have fields := fields_inj [r, D] [disclosure m P i, desc p m (P ++ [i])] rfl
        (by simp [hr, hD]) (by simp [disclosure_fits, desc_fits]) rest
      exact ⟨call, by simpa using fields⟩
  · rintro ⟨call, rfl, rfl⟩
    exact signed_call m call

end Cylor.Signing
