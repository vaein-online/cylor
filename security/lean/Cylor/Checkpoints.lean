/- Cylor v3 §7. Keep z[b], z[b-32], …, z[32] in the order in which
the signer visits them on the way to the public endpoint z[0]. -/
import Cylor.Disclosure

namespace Cylor.Disclosure

open Wire

/-- The endpoint alone is public. Every other value is signing material. -/
structure Checkpoints (α : Type) (p : Profile) where
  endpoint : α
  points : Vector α (p.width / 32)

namespace Checkpoints

variable {p : Profile} {α : Type} {m : Type → Type} [Monad m]

private theorem aligned (p : Profile) : 32 * (p.width / 32) = p.width := by
  have all : ∀ c, c < 16 → 32 * (width c / 32) = width c := by decide
  exact all _ p.low.isLt

/-- Push the current value before walking the next stride. Tail recursive
even at width 2^24, and no second traversal for the endpoint. -/
@[specialize] private def fill (link : α → m α) :
    (left : Nat) → (acc : Array α) → acc.size + left = p.width / 32 → α → m (Checkpoints α p)
  | 0, acc, h, x => pure ⟨x, ⟨acc, h⟩⟩
  | n + 1, acc, h, x => do
    fill link n (acc.push x) (by rw [Array.size_push]; omega) (← forward link 32 x)

def build (p : Profile) (link : α → m α) (last : α) : m (Checkpoints α p) :=
  fill link (p.width / 32) (Array.mkEmpty (p.width / 32)) (by simp) last

def steps (i : Fin p.width) := (p.width - (i.val + 1)) % 32

theorem steps_le (i : Fin p.width) : steps i ≤ 31 :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 32 > 0))

def read (link : α → m α) (c : Checkpoints α p) (i : Fin p.width) : m α :=
  let j := (p.width - (i.val + 1)) / 32
  forward link (steps i) (c.points[j]'(by
    have := aligned p
    unfold j
    omega))

section Deterministic

variable (link : α → Id α) (last : α)

private theorem fill_correct (n : Nat) (acc : Array α) (h : acc.size + n = p.width / 32)
    (ok : ∀ j (hj : j < acc.size), acc[j] = forward link (32 * j) last) :
    let c : Checkpoints α p := fill link n acc h (forward link (32 * acc.size) last)
    c.endpoint = Disclosure.endpoint link p.width last ∧
      ∀ j (hj : j < p.width / 32), c.points[j] = forward link (32 * j) last := by
  induction n generalizing acc with
  | zero =>
    simp only [fill, Id.pure_eq]
    constructor
    · rw [show 32 * acc.size = p.width by have := aligned p; omega]; rfl
    · exact fun j hj => ok j (by omega)
  | succ n ih =>
    simp only [fill, Id.bind_eq, forward_add]
    simp only [show 32 * acc.size + 32 = 32 * (acc.push (forward link (32 * acc.size) last)).size by
      rw [Array.size_push]; omega]
    apply ih
    intro j hj
    by_cases lt : j < acc.size
    · rw [Array.getElem_push_lt acc _ j lt, ok j lt]
    · rw [Array.size_push] at hj
      obtain rfl : j = acc.size := by omega
      rw [Array.getElem_push_eq]

private theorem correct (p : Profile) :
    let c : Checkpoints α p := build p link last
    c.endpoint = Disclosure.endpoint link p.width last ∧
      ∀ j (hj : j < p.width / 32), c.points[j] = forward link (32 * j) last := by
  exact fill_correct (p := p) link last (p.width / 32) (Array.mkEmpty (p.width / 32))
      (by simp) (by simp)

theorem build_endpoint (p : Profile) :
    (build p link last).endpoint = Disclosure.endpoint link p.width last :=
  (correct link last p).1

theorem read_build (i : Fin p.width) :
    read link (build p link last) i = disclose link i last := by
  rw [read, (correct link last p).2, forward_add, steps, Nat.div_add_mod]
  rfl

end Deterministic

variable {n : Type → Type} [Monad n] (R : Crypto.Related m n) {link : α → m α}
    {link' : α → n α} (same : ∀ x, R.rel (link x) (link' x))
include same

theorem build_related (p : Profile) (last : α) :
    R.rel (build p link last) (build p link' last) := by
  suffices ∀ left acc (h : Array.size acc + left = p.width / 32) x,
      R.rel (fill (p := p) link left acc h x) (fill link' left acc h x) from this _ _ _ _
  intro left
  induction left with
  | zero => exact fun _ _ _ => R.pure _
  | succ _ ih => exact fun _ _ _ => R.bind (forward_related R same 32 _) fun _ => ih _ _ _

theorem read_related (c : Checkpoints α p) (i : Fin p.width) :
    R.rel (read link c i) (read link' c i) :=
  forward_related R same _ _

end Checkpoints
end Cylor.Disclosure
