/-
Project a reachable v3 signing trace onto one sequential XMSS signing
oracle. Empty messages advance the private oracle over unused leaves.
This is a reduction, never an operation on a live signing authority.
-/
import Cylor.Accepted

namespace Cylor.Reduction

open Signing Wire

private def digit (e : Entry) := e.call.address.getLastD 0

private def inBlock (p : Profile) (P : List Nat) (j : Nat) (e : Entry) : Bool :=
  decide (e.call.address.dropLast = P ∧ digit e / leaves p = j)

/-- Real invocations at this coordinate, in time order. -/
def requests (p : Profile) (m : Material) (t : Trace) (P : List Nat) (j : Nat) :=
  ((log p m t).filter (inBlock p P j)).map fun e => (digit e % leaves p, e.input)

/-- Starting at leaf n, ask for the next requested input only after
advancing the cursor to its leaf. There is no padding after the last call. -/
def pad (n : Nat) : List (Nat × Bytes) → List Bytes
  | [] => []
  | (i, x) :: xs => List.replicate (i - n) [] ++ x :: pad (i + 1) xs

def queries (p : Profile) (m : Material) (t : Trace) (P : List Nat) (j : Nat) :=
  pad 0 (requests p m t P j)

private theorem same_slot {ds P : List Nat} {i k : Nat}
    (h : Allocator.index 1 ds (P ++ [i]) < Allocator.index 1 ds (P ++ [k])) : i < k := by
  induction P generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [Allocator.index] at h
    | cons b bs =>
      simp [Allocator.index] at h
      exact Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt h (Nat.mul_le_mul_right _ ge)
  | cons a P ih =>
    cases ds with
    | nil => simp [Allocator.index] at h
    | cons b bs =>
      apply ih (ds := bs)
      simpa [Allocator.index] using h

private theorem address {p m t e} (mem : e ∈ log p m t) :
    e.call.address = e.call.address.dropLast ++ [digit e] := by
  have call : e.call ∈ calls p t := by
    rw [← log_calls p m t]
    exact List.mem_map_of_mem Entry.call mem
  obtain ⟨P, i, h⟩ := split_call call
  simp [digit, h, List.getLastD_concat]

/-- A single block sees strictly increasing leaf numbers, including
certificate invocations and invocations whose replies are lost. -/
theorem requests_ordered (p m t P j) :
    (requests p m t P j).Pairwise (fun a b => a.1 < b.1) := by
  let ds := Allocator.profile p.high p.low
  have h : (calls p t).Pairwise (Allocator.Before ds) :=
    (Allocator.trace_order (Allocator.initial_valid (ds := ds)
      (by simp [ds, Allocator.profile, List.replicate_succ])) t.events).order
  rw [← log_calls p m t, List.pairwise_map] at h
  apply List.pairwise_map.mpr
  apply (h.filter (inBlock p P j)).imp_of_mem
  intro a b ha hb before
  obtain ⟨ma, pa, ja⟩ := (show a ∈ log p m t ∧ a.call.address.dropLast = P ∧
    digit a / leaves p = j by simpa [inBlock] using ha)
  obtain ⟨mb, pb, jb⟩ := (show b ∈ log p m t ∧ b.call.address.dropLast = P ∧
    digit b / leaves p = j by simpa [inBlock] using hb)
  have earlier := before.1
  rw [address ma, address mb, pa, pb] at earlier
  have lt := same_slot earlier
  have da := Nat.div_add_mod (digit a) (leaves p)
  have db := Nat.div_add_mod (digit b) (leaves p)
  rw [ja] at da
  rw [jb] at db
  change digit a % leaves p < digit b % leaves p
  omega

private theorem pad_spec {xs : List (Nat × Bytes)} {n limit : Nat}
    (order : xs.Pairwise (fun a b => a.1 < b.1)) (room : n ≤ limit)
    (valid : ∀ a ∈ xs, n ≤ a.1 ∧ a.1 < limit) :
    n + (pad n xs).length ≤ limit ∧
    ∀ a ∈ xs, (pad n xs)[a.1 - n]? = some a.2 := by
  induction xs generalizing n with
  | nil => simp [pad, room]
  | cons a xs ih =>
    rcases a with ⟨i, x⟩
    obtain ⟨lo, hi⟩ := valid (i, x) (by simp)
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    obtain ⟨bound, placed⟩ := ih rest (n := i + 1) hi (fun a mem =>
      ⟨first a mem, (valid a (List.mem_cons_of_mem _ mem)).2⟩)
    change n ≤ i at lo
    constructor
    · simp only [pad, List.length_append, List.length_replicate, List.length_cons]
      omega
    · intro a mem
      simp only [pad]
      rcases List.mem_cons.mp mem with rfl | tail
      · rw [List.getElem?_append_right (by simp)]
        simp
      · have later : i < a.1 := first a tail
        rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          show a.1 - n - (i - n) = a.1 - (i + 1) + 1 by omega,
          List.getElem?_cons_succ]
        exact placed a tail

/-- Each invocation gets the same leaf and input in the sequential game.
Even with gaps the number of signing queries fits the usable block. -/
theorem queries_spec (p m t P j) :
    (queries p m t P j).length ≤ min (leaves p) p.width ∧
    ∀ a ∈ requests p m t P j, (queries p m t P j)[a.1]? = some a.2 := by
  have valid : ∀ a ∈ requests p m t P j, 0 ≤ a.1 ∧ a.1 < min (leaves p) p.width := by
    intro a h
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp h
    have entry := (List.mem_filter.mp mem).1
    have call : e.call ∈ calls p t := by
      rw [← log_calls p m t]
      exact List.mem_map_of_mem Entry.call entry
    obtain ⟨Q, i, eq⟩ := split_call call
    have atSlot : (⟨Q ++ [i], e.call.document⟩ : Allocator.Call) ∈ calls p t := by
      rw [← eq]
      exact call
    have pos := position atSlot
    simp only [digit, eq, List.getLastD_concat]
    exact ⟨Nat.zero_le _, Nat.lt_min.mpr ⟨pos.leaf,
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) pos.digit⟩⟩
  simpa [queries] using pad_spec (requests_ordered p m t P j) (Nat.zero_le _) valid

private theorem pad_mem {n xs x} (mem : x ∈ pad n xs) :
    x = [] ∨ ∃ a ∈ xs, a.2 = x := by
  induction xs generalizing n with
  | nil => simp [pad] at mem
  | cons a xs ih =>
    rcases a with ⟨i, y⟩
    simp only [pad, List.mem_append, List.mem_replicate, List.mem_cons] at mem
    rcases mem with ⟨_, rfl⟩ | rfl | tail
    · exact .inl rfl
    · exact .inr ⟨_, List.mem_cons_self _ _, rfl⟩
    rcases ih tail with eq | ⟨a, ha, same⟩
    · exact .inl eq
    · exact .inr ⟨a, List.mem_cons_of_mem _ ha, same⟩

private theorem level_nonempty {S R msg ctx M P cs Q i x sig}
    (level : Level S R msg ctx M P cs Q i x sig) : x ≠ [] := by
  induction level with
  | deeper _ ih => exact ih
  | message | child => simp [msgInput, childInput, F, B, marker]

/-- Empty fillers cannot equal any child or message frame, even when the
document itself is empty. -/
theorem level_fresh {S R msg ctx M P cs Q i x sig} (level : Level S R msg ctx M P cs Q i x sig)
    {p m t} (fresh : ∀ k, (honest p m t).signed Q k ≠ some x) (j : Nat) :
    x ∉ queries p m t Q j := by
  intro mem
  rcases pad_mem mem with empty | ⟨a, member, same⟩
  · exact level_nonempty level empty
  · obtain ⟨e, belongs, rfl⟩ := List.mem_map.mp member
    obtain ⟨entry, selected⟩ := List.mem_filter.mp belongs
    exact unqueried_iff.mp fresh e entry (of_decide_eq_true selected).1 same

/-- A winning message and signature for the embedded key, taken from
the candidate itself. Freshness includes every sequential padding call. -/
def Win (p : Profile) (m : Material) (t : Trace) (S : Scheme)
    (cs : List (ChildRec S)) (msg : MsgRec S) (ctx M : Bytes) : Prop :=
  ∃ Q i pk x sig,
    Level S (root p m) msg ctx M [] cs Q i x sig ∧
    Opened (honest p m t) Q ∧ i < p.width ∧ i / leaves p < keys p.width ∧
    S.keyOf (desc p m Q) (i / leaves p) = some pk ∧
    S.xverify pk (i % leaves p) x sig = true ∧
    x ∉ queries p m t Q (i / leaves p)

theorem located {p m t S cs msg ctx M} (width : S.b = p.width) (block : S.s = leaves p)
    (f : ForgedIn S (honest p m t) [] cs msg ctx M) : Win p m t S cs msg ctx M := by
  obtain ⟨Q, i, pk, x, sig, level, opened, bound, key, ok, fresh⟩ := f
  rw [width] at bound
  rw [block] at key ok
  exact ⟨Q, i, pk, x, sig, level, opened, bound, key_in_range p.low.isLt bound, key, ok,
    level_fresh level fresh _⟩

/-- Preserve both the accepted record and its decoded signature. -/
theorem among {p m t S D R xs} (width : S.b = p.width) (block : S.s = leaves p)
    (f : History.ForgedAmong S (honest p m t) p D R xs) :
    ∃ e ∈ xs, ∃ pkg, (historyPackage p).decode e.record.package = some pkg ∧
      Win p m t S (pkg.sig.children.map R.child) (R.message pkg.sig.message)
        (History.context D e.endpoint.k e.endpoint.before) e.record.document := by
  obtain ⟨e, mem, pkg, decoded, inside⟩ := f
  exact ⟨e, mem, pkg, decoded, located width block inside⟩

/-- An opened descriptor can be assigned a challenge number at root
setup or during a parent invocation. No completed activation is needed. -/
theorem opened_slot {p m t Q} (opened : Opened (honest p m t) Q) :
    Q = [] ∨ ⟨Q, none⟩ ∈ calls p t := by
  cases opened with
  | root => exact .inl rfl
  | child _ logged =>
    obtain ⟨doc, mem⟩ := signed_iff.mp logged
    obtain ⟨call, eq⟩ := entry_iff.mp mem
    cases doc with
    | none => exact .inr call
    | some req => exact absurd eq label_ne

open Crypto Crypto.V3

/-- Direct specialization to a candidate accepted by the byte verifier
without a matching invocation at the exact returned address. -/
theorem accepted {sha512 : Bytes → Fixed 64} {p : Profile} {m : Material} {t : Trace}
    {ctx M bytes addr}
    (ok : verify (ofPure sha512 m.rootHash) (Signing.publicKey p m) ctx M bytes = some addr)
    (missing : ⟨addr, some ⟨ctx, M⟩⟩ ∉ calls p t) :
    ∃ sig, (signature p).decode bytes = some sig ∧ addr = sig.address ∧
      Win p m t (scheme (ofPure sha512 m.rootHash) p (instanceOf m))
        (sig.children.map (childRec (ofPure sha512 m.rootHash) p (instanceOf m)))
        (msgRec (ofPure sha512 m.rootHash) p (instanceOf m) sig.message) ctx M := by
  obtain ⟨sig, decoded, same, issued | forged⟩ := verify_authentic sha512 p m t ok
  · exact absurd issued.1 missing
  · exact ⟨sig, decoded, same, located rfl rfl forged⟩

end Cylor.Reduction
