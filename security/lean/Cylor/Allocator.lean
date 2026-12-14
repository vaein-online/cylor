/-
Cylor §6. A branch stores just the active slots. The shape is a list of
widths, so the small nonuniform test tree uses the same code as v3.
-/
import Cylor.Encoding
import Cylor.Packing

namespace Cylor.Allocator

/-- At an active parent the next counter is i+1, even while its child
still has work. Only the active child needs a saved certificate. -/
inductive Branch where
  | next (counter : Nat)
  | active (i : Nat) (cert : Bytes) (child : Branch)
  deriving Repr, DecidableEq

def Bounded : List Nat → Branch → Prop
  | [], _ => False
  | b :: _, .next i => i ≤ b
  | b :: bs, .active i _ child => i < b ∧ Bounded bs child

def certificates : Branch → List Bytes
  | .next _ => []
  | .active _ cert c => cert :: certificates c

/-- A nonempty address identifies a slot and position. The remaining
widths are empty exactly when this position signs a document. -/
inductive Located : List Nat → List Nat → List Nat → Prop
  | here {b i bs} : i < b → Located (b :: bs) [i] bs
  | down {b i bs a r} : i < b → Located bs a r → Located (b :: bs) (i :: a) r

theorem Located.nonempty {ds a r} (h : Located ds a r) : a ≠ [] := by
  cases h <;> simp

/-- The crash outcome is committed first. The installation continuation
is volatile and is only used with a completed child certificate. -/
structure Plan where
  address : List Nat
  remaining : List Nat
  parents : List Bytes
  burn : Branch
  install : Bytes → Branch

def here (b : Nat) (bs : List Nat) (i : Nat) : Option Plan :=
  if i < b then
    some ⟨[i], bs, [], .next (i+1), fun cert => .active i cert (.next 0)⟩
  else none

def descend (i : Nat) (cert : Bytes) (p : Plan) : Plan :=
  ⟨i :: p.address, p.remaining, cert :: p.parents, .active i cert p.burn,
   fun result => .active i cert (p.install result)⟩

/-- Search the live branch first. Carry to the parent only when the
child has no remaining position. No enumeration of future slots. -/
def plan : List Nat → Branch → Option Plan
  | [], _ => none
  | b :: bs, .next i => here b bs i
  | b :: bs, .active i cert child =>
    match plan bs child with
    | none => here b bs (i+1)
    | some p => some (descend i cert p)

theorem live_final_child {b bs i cert c p} (last : i+1 = b)
    (live : plan bs c = some p) :
    plan (b :: bs) (.active i cert c) = some (descend i cert p) := by
  subst b
  simp [plan, live]

/- Two ways to count the same depth-first traversal. With k = 1 each
parent counts once, so every XMSS call has its own place. With k = 0
only bottom leaves count, giving the mixed-radix ordinal of §5. These
numbers are proof measures, never stored counters. -/
def span (k : Nat) : List Nat → Nat
  | [] => 1
  | b :: bs => k + b * span k bs

def total (k : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => b * span k bs

def index (k : Nat) : List Nat → List Nat → Nat
  | _ :: bs, i :: is => i * span k bs + if is = [] then 0 else k + index k bs is
  | _, _ => 0

def cut (k : Nat) : List Nat → Branch → Nat
  | [], _ => 0
  | _ :: bs, .next i => i * span k bs
  | _ :: bs, .active i _ c => i * span k bs + (k + cut k bs c)

theorem cut_le {ds c} (h : Bounded ds c) (k : Nat) : cut k ds c ≤ total k ds := by
  induction ds generalizing c with
  | nil => simp [Bounded] at h
  | cons b bs ih =>
    cases c with
    | next i => exact Nat.mul_le_mul_right _ (show i ≤ b from h)
    | active i cert child =>
      obtain ⟨hi, hc⟩ := (show i < b ∧ Bounded bs child from h)
      have m := Nat.mul_le_mul_right (span k bs) hi
      rw [Nat.succ_mul] at m
      have lt := ih hc
      cases bs with
      | nil => simp [Bounded] at hc
      | cons => simp only [cut, span, total] at *; omega

/-- Both continuations are bounded. Installing a child accounts for just
the parent. Abandoning it advances over its entire subtree. -/
structure Sound (ds : List Nat) (p : Plan) : Prop where
  located : Located ds p.address p.remaining
  burned : Bounded ds p.burn
  activated : p.remaining ≠ [] → ∀ cert, Bounded ds (p.install cert)
  skip : ∀ k, cut k ds p.burn = index k ds p.address + span k p.remaining
  enter : p.remaining ≠ [] → ∀ cert k,
    cut k ds (p.install cert) = index k ds p.address + k

def Correct (ds : List Nat) (c : Branch) : Option Plan → Prop
  | none => ∀ k, cut k ds c = total k ds
  | some p => Sound ds p ∧ ∀ k, index k ds p.address = cut k ds c

private theorem here_ok {b bs i} (h : i ≤ b) :
    Correct (b :: bs) (.next i) (here b bs i) := by
  unfold here
  split
  · rename_i lt
    refine ⟨⟨.here lt, lt, ?_, ?_, ?_⟩, ?_⟩
    · intro nonempty cert
      cases bs <;> simp_all [Bounded]
    · intro k; simp [index, cut, Nat.succ_mul]
    · intro nonempty cert k
      cases bs <;> simp_all [cut, index]
    · intro k; simp [index, cut]
  · have : i = b := by omega
    subst i
    exact fun _ => rfl

theorem plan_correct {ds c} (valid : Bounded ds c) : Correct ds c (plan ds c) := by
  induction ds generalizing c with
  | nil => simp [Bounded] at valid
  | cons b bs ih =>
    cases c with
    | next i => exact here_ok valid
    | active i cert child =>
      obtain ⟨hi, hc⟩ := (show i < b ∧ Bounded bs child from valid)
      have sub := ih hc
      simp only [plan]
      cases e : plan bs child with
      | none =>
        rw [e] at sub
        have carry (k) : cut k (b :: bs) (.active i cert child) =
            cut k (b :: bs) (.next (i+1)) := by
          have full := sub k
          cases bs with
          | nil => simp [Bounded] at hc
          | cons => simp only [cut, total, span, Nat.succ_mul] at *; omega
        have base := here_ok (bs := bs) hi
        cases t : here b bs (i+1) <;> rw [t] at base
        · exact fun k => (carry k).trans (base k)
        · exact ⟨base.1, fun k => (base.2 k).trans (carry k).symm⟩
      | some p =>
        rw [e] at sub
        obtain ⟨s, start⟩ := sub
        refine ⟨⟨.down hi s.located, ⟨hi, s.burned⟩,
          fun nr x => ⟨hi, s.activated nr x⟩, ?_, ?_⟩, ?_⟩
        · intro k
          simp [descend, cut, index, s.located.nonempty, s.skip, Nat.add_assoc]
        · intro nr x k
          simp [descend, cut, index, s.located.nonempty, s.enter nr, Nat.add_assoc]
        · intro k
          simp [descend, cut, index, s.located.nonempty, start]

theorem span_one_pos (ds) : 0 < span 1 ds := by
  cases ds <;> simp [span] <;> omega

theorem Located.interval {ds a r} (h : Located ds a r) (k : Nat) :
    index k ds a + span k r ≤ total k ds := by
  induction h with
  | @here b i bs hi =>
    simpa [index, total, Nat.succ_mul] using Nat.mul_le_mul_right (span k bs) hi
  | @down b i bs a r hi ha ih =>
    have m := Nat.mul_le_mul_right (span k bs) hi
    rw [Nat.succ_mul] at m
    cases bs with
    | nil => cases ha
    | cons =>
      simp [index, total, span, ha.nonempty] at ih m ⊢
      omega

/-- Every address beginning with a lost reservation falls strictly
before the end of that reservation's interval, including the parent. -/
theorem Located.subtree {ds a r suffix t} (h : Located ds a r)
    (other : Located ds (a ++ suffix) t) :
    index 1 ds (a ++ suffix) < index 1 ds a + span 1 r := by
  induction h with
  | @here b i bs hi =>
    change Located (b :: bs) (i :: suffix) t at other
    cases other with
    | here => simp [span_one_pos]
    | down _ tail =>
      have limit := tail.interval 1
      have pos := span_one_pos t
      cases bs with
      | nil => cases tail
      | cons =>
        simp [index, total, span, tail.nonempty] at limit ⊢
        omega
  | @down b i bs a r hi ha ih =>
    change Located (b :: bs) (i :: (a ++ suffix)) t at other
    cases a with
    | nil => cases ha
    | cons =>
      cases other with
      | down _ tail =>
        have bound := ih tail
        simp [index] at bound ⊢
        omega

/-- No parent counter alone decides exhaustion. -/
theorem exhausted_iff {ds c} (valid : Bounded ds c) :
    plan ds c = none ↔ cut 1 ds c = total 1 ds := by
  have ok := plan_correct valid
  cases e : plan ds c <;> rw [e] at ok
  · exact ⟨fun _ => ok 1, fun _ => rfl⟩
  · rename_i p
    have bound := ok.1.located.interval 1
    rw [ok.2] at bound
    have pos := span_one_pos p.remaining
    exact ⟨by simp, fun h => by omega⟩

/-- A v3 shape fixes both nibbles. Nonuniform toy shapes have no wire code. -/
def profile (depth widthCode : Fin 16) :=
  List.replicate (depth.val + 1) (width widthCode.val)

theorem uniform_span (d b : Nat) : span 0 (List.replicate d b) = b ^ d := by
  induction d with
  | zero => simp [span]
  | succ d ih => simp [List.replicate_succ, span, ih, Nat.pow_succ, Nat.mul_comm]

theorem capacity (d w : Fin 16) :
    total 0 (profile d w) = width w.val ^ (d.val + 1) := by
  simp [profile, List.replicate_succ, total, uniform_span, Nat.pow_succ, Nat.mul_comm]

/-- The mixed-radix proof measure agrees with §5's accumulator on
every full address of a uniform tree. -/
theorem ordinal_fold {b d a} (h : Located (List.replicate d b) a []) (start : Nat) :
    a.foldl (fun n i => n * b + i) start = start * b ^ d + index 0 (List.replicate d b) a := by
  induction d generalizing a start with
  | zero => cases h
  | succ d ih =>
    rw [List.replicate_succ] at h ⊢
    cases a with
    | nil => cases h
    | cons i a =>
      cases a with
      | nil =>
        cases d with
        | zero => simp [index, span]
        | succ d =>
          rw [List.replicate_succ] at h
          cases h with
          | down _ t => cases t
      | cons j js =>
        cases h with
        | down _ t =>
          rw [List.foldl_cons, ih t, Nat.add_mul, Nat.mul_assoc]
          simp [index, uniform_span, Nat.pow_succ', Nat.add_assoc]

set_option exponentiation.threshold 384 in
theorem max_profile :
    total 0 (profile 15 15) = 2 ^ 384 ∧
    index 0 (profile 15 15) (List.replicate 16 (2^24 - 1)) = 2 ^ 384 - 1 := by
  decide

private theorem bottom_span_pos {ds : List Nat} (positive : ∀ b ∈ ds, 0 < b) :
    0 < span 0 ds := by
  induction ds with
  | nil => decide
  | cons b bs ih =>
    simp only [span, Nat.zero_add]
    exact Nat.mul_pos (positive b (by simp)) (ih fun i hi => positive i (by simp [hi]))

/-- On any positive shape, including every v3 profile, exhaustion
coincides with having consumed all bottom positions, even after skips. -/
theorem bottom_exhausted {ds c} (valid : Bounded ds c) (positive : ∀ b ∈ ds, 0 < b) :
    plan ds c = none ↔ cut 0 ds c = total 0 ds := by
  have ok := plan_correct valid
  cases e : plan ds c <;> rw [e] at ok
  · exact ⟨fun _ => ok 0, fun _ => rfl⟩
  · rename_i p
    have within {shape a r} (loc : Located shape a r)
        (pos : ∀ b ∈ shape, 0 < b) : ∀ b ∈ r, 0 < b := by
      induction loc with
      | here => exact fun i hi => pos i (by simp [hi])
      | down _ _ ih => exact ih fun i hi => pos i (by simp [hi])
    have pos := bottom_span_pos (within ok.1.located positive)
    have bound := ok.1.located.interval 0
    rw [ok.2] at bound
    exact ⟨by simp, fun _ => by omega⟩

theorem profile_exhausted {d w c} (valid : Bounded (profile d w) c) :
    plan (profile d w) c = none ↔
      cut 0 (profile d w) c = width w.val ^ (d.val + 1) := by
  rw [← capacity, bottom_exhausted valid]
  intro b mem
  have eq : b = width w.val := (List.mem_replicate.mp mem).2
  rw [eq]
  exact Nat.pow_pos (by decide)

/-- During recovery, retain the first n authenticated certificates.
If the next certificate is lost, its parent's committed counter is
authoritative and the entire child must be abandoned. -/
def abandon : Nat → Branch → Branch
  | _, .next i => .next i
  | 0, .active i _ _ => .next (i+1)
  | n+1, .active i cert c => .active i cert (abandon n c)

theorem abandon_safe {ds c} (valid : Bounded ds c) (n : Nat) :
    Bounded ds (abandon n c) ∧ certificates (abandon n c) = (certificates c).take n ∧
    ∀ k, cut k ds c ≤ cut k ds (abandon n c) := by
  induction ds generalizing c n with
  | nil => simp [Bounded] at valid
  | cons b bs ih =>
    cases c with
    | next i => simp [abandon, certificates, valid]
    | active i cert child =>
      obtain ⟨hi, hc⟩ := (show i < b ∧ Bounded bs child from valid)
      cases n with
      | zero =>
        refine ⟨hi, rfl, fun k => ?_⟩
        have limit := cut_le hc k
        cases bs with
        | nil => simp [Bounded] at hc
        | cons => simp only [abandon, cut, span, total, Nat.succ_mul] at *; omega
      | succ n =>
        obtain ⟨bounded, cache, later⟩ := ih hc n
        refine ⟨⟨hi, bounded⟩, by simp [certificates, abandon, cache], fun k => ?_⟩
        exact Nat.add_le_add_left (Nat.add_le_add_left (later k) k) _

end Cylor.Allocator
