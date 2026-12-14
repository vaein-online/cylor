/-
A single root's signing authority. An invocation denotes entry into XMSS,
even if the operation never returns a usable result. Opaque record bytes
come from the trusted signer in this model. No cryptography or storage
implementation is assumed to have been verified here.
-/
import Cylor.Allocator

namespace Cylor.Allocator

/-- Plain and application documents enter the same allocator. -/
structure Request where
  context : Bytes
  message : Bytes
  deriving DecidableEq, Repr

/-- A child call certifies its own address. A bottom call signs the request. -/
structure Call where
  address : List Nat
  document : Option Request
  deriving DecidableEq, Repr

def Plan.call (p : Plan) (r : Request) : Call :=
  ⟨p.address, if p.remaining = [] then some r else none⟩

inductive Phase where
  | idle (branch : Branch)
  | reserved (p : Plan) (request : Request)
  | signed (p : Plan) (record : Bytes)
  | stopped (branch : Branch)

/-- During either volatile phase the durable write has already committed.
No recovery path obtains the volatile continuation from storage. -/
def Phase.stored : Phase → Branch
  | .idle c | .stopped c => c
  | .reserved p _ | .signed p _ => p.burn

structure State where
  epoch : Nat
  phase : Phase

def initial : State := ⟨0, .idle (.next 0)⟩

inductive Command where
  | reserve (request : Request)
  | invoke (record : Bytes)
  | finish
  | resend
  | interrupt
  | abandon (keep : Nat)
  | recover
  deriving Repr

structure Event where
  epoch : Nat
  command : Command
  deriving Repr

inductive Report where
  | refused
  | exhausted
  | reserved (address : List Nat)
  | invoked (call : Call)
  | activated
  | delivered (certs : List Bytes) (record : Bytes)
  | cached (certs : List Bytes)
  | stopped
  | recovered
  deriving Repr, DecidableEq

/-- A trusted interrupt includes loss of ownership, abort or crash.
Recovery stands for a successful check of the current store and exclusive
ownership. An uncertain store stays stopped. A stale request cannot even
invoke the primitive. -/
def step (ds : List Nat) (s : State) (e : Event) : State × Report :=
  if e.epoch ≠ s.epoch then (s, .refused) else
  match e.command, s.phase with
  | .interrupt, _ => (⟨s.epoch+1, .stopped s.phase.stored⟩, .stopped)
  | .abandon n, .stopped c => (⟨s.epoch, .stopped (abandon n c)⟩, .stopped)
  | .recover, .stopped c => (⟨s.epoch, .idle c⟩, .recovered)
  | .reserve r, .idle c =>
    match plan ds c with
    | none => (s, .exhausted)
    | some p => (⟨s.epoch, .reserved p r⟩, .reserved p.address)
  | .invoke bytes, .reserved p r =>
    (⟨s.epoch, .signed p bytes⟩, .invoked (p.call r))
  | .finish, .signed p bytes =>
    if p.remaining = [] then
      (⟨s.epoch, .idle p.burn⟩, .delivered p.parents bytes)
    else
      (⟨s.epoch, .idle (p.install bytes)⟩, .activated)
  | .resend, .idle c => (s, .cached (certificates c))
  | _, _ => (s, .refused)

theorem stale_refused {ds s e} (stale : e.epoch ≠ s.epoch) :
    step ds s e = (s, .refused) := by simp [step, stale]

theorem resend_cached (ds n c) :
    step ds ⟨n, .idle c⟩ ⟨n, .resend⟩ = (⟨n, .idle c⟩, .cached (certificates c)) := by
  simp [step]

theorem reserve_commits {ds c p} (n r) (h : plan ds c = some p) :
    step ds ⟨n, .idle c⟩ ⟨n, .reserve r⟩ =
      (⟨n, .reserved p r⟩, .reserved p.address) ∧
    (step ds ⟨n, .idle c⟩ ⟨n, .reserve r⟩).1.phase.stored = p.burn := by
  simp [step, h, Phase.stored]

/-- Only an already committed reservation can produce an invocation.
The transition consumes its authority to call, before any delivery. -/
theorem invocation_reserved {ds s e q} (h : (step ds s e).2 = .invoked q) :
    ∃ p r bytes, s.phase = .reserved p r ∧ s.phase.stored = p.burn ∧
      q = p.call r ∧ (step ds s e).1.phase = .signed p bytes := by
  by_cases he : e.epoch ≠ s.epoch
  · simp [stale_refused he] at h
  cases cmd : e.command <;> cases ph : s.phase <;>
    simp [step, he, cmd, ph, Phase.stored] at h ⊢
  · split at h <;> contradiction
  · exact ⟨_, _, ⟨rfl, rfl⟩, rfl, h.symm, rfl⟩
  · split at h <;> contradiction

def Valid (ds : List Nat) : Phase → Prop
  | .idle c | .stopped c => Bounded ds c
  | .reserved p _ | .signed p _ => Sound ds p

theorem stored_bounded {ds phase} (h : Valid ds phase) : Bounded ds phase.stored := by
  cases phase with
  | idle | stopped => exact h
  | reserved | signed => exact Sound.burned h

/-- The earliest possible next invocation. During a reservation this
includes its own call. After a parent call its child may still be installed. -/
def lower (k : Nat) (ds : List Nat) : Phase → Nat
  | .idle c | .stopped c => cut k ds c
  | .reserved p _ => index k ds p.address
  | .signed p _ => index k ds p.address + if p.remaining = [] then 1 else k

theorem lower_le_stored {ds phase} (h : Valid ds phase) (k : Nat) :
    lower k ds phase ≤ cut k ds phase.stored := by
  cases phase with
  | idle | stopped => exact Nat.le_refl _
  | reserved p r =>
    simp only [lower, Phase.stored, Sound.skip h]
    omega
  | signed p bytes =>
    simp only [lower, Phase.stored, Sound.skip h]
    cases p.remaining <;> simp [span]

structure Advances (ds : List Nat) (s t : State) : Prop where
  valid : Valid ds t.phase
  mono : ∀ k, lower k ds s.phase ≤ lower k ds t.phase
  epoch : s.epoch ≤ t.epoch

theorem step_advances {ds s} (h : Valid ds s.phase) (e : Event) :
    Advances ds s (step ds s e).1 := by
  have stay : Advances ds s s := ⟨h, fun _ => Nat.le_refl _, Nat.le_refl _⟩
  unfold step
  split
  · exact stay
  split
  · exact ⟨stored_bounded h, lower_le_stored h, Nat.le_succ _⟩
  · rename_i n c _ hp
    rw [hp] at h
    have safe := abandon_safe h n
    exact ⟨safe.1, fun k => by rw [hp]; exact safe.2.2 k, Nat.le_refl _⟩
  · rename_i c _ hp
    rw [hp] at h
    exact ⟨h, fun k => by rw [hp]; exact Nat.le_refl _, Nat.le_refl _⟩
  · rename_i r c _ hp
    rw [hp] at h
    have ok := plan_correct h
    split
    · exact stay
    · rename_i p eq
      rw [eq] at ok
      exact ⟨ok.1, fun k => by rw [hp]; exact Nat.le_of_eq (ok.2 k).symm, Nat.le_refl _⟩
  · rename_i bytes p r _ hp
    rw [hp] at h
    exact ⟨h, fun k => by rw [hp]; exact Nat.le_add_right _ _, Nat.le_refl _⟩
  · rename_i p bytes _ hp
    have ok : Sound ds p := by rw [hp] at h; exact h
    split
    · exact ⟨ok.burned, fun k => by
        have le := lower_le_stored h k
        rw [hp] at le ⊢
        exact le, Nat.le_refl _⟩
    · rename_i nr
      exact ⟨ok.activated nr bytes, fun k => by
        rw [hp]
        simp [lower, nr, ok.enter nr], Nat.le_refl _⟩
  · exact stay
  · exact stay

end Cylor.Allocator
