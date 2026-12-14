/-
A digest provider that can fail. Result: a failed call never changes a
key, a verdict or a state. The run fails, or it returns exactly what the run
without failures returns.

    verify flaky key ctx M sig = none ∨
      verify flaky key ctx M sig = some (verify hashes key ctx M sig)

`flaky` fails or answers as `hashes` does. The same is shown for key setup,
`step` and `replay`, for a provider with a state and errors, which is what `IO` is,
and with an exact count: a provider that fails its call number `n` fails
the run exactly when the run reaches that call.

Not covered: a provider that answers with a wrong digest.
-/
import Cylor.Compact

namespace Cylor.Crypto

/-! ## The providers -/

/-- On every input `flaky` fails, or it answers as `hashes` does. Whether it
fails depends on the input alone. -/
structure FailsOrAnswers (flaky : Hashes Option) (hashes : Hashes Id) : Prop where
  sha512 : ∀ x, flaky.sha512 x = none ∨ flaky.sha512 x = some (hashes.sha512 x)
  sha3_512 : ∀ x, flaky.sha3_512 x = none ∨ flaky.sha3_512 x = some (hashes.sha3_512 x)

/-- A provider with a state and errors. From every state, each call ends in
an error, or it answers as `hashes` does. Whether it fails may depend on
the state, so on every call made before. -/
structure ThrowsOrAnswers {ε σ : Type} (provider : Hashes (EStateM ε σ)) (hashes : Hashes Id) :
    Prop where
  sha512 : ∀ x s, (∃ e s', provider.sha512 x s = .error e s') ∨
    ∃ s', provider.sha512 x s = .ok (hashes.sha512 x) s'
  sha3_512 : ∀ x s, (∃ e s', provider.sha3_512 x s = .error e s') ∨
    ∃ s', provider.sha3_512 x s = .ok (hashes.sha3_512 x) s'

/-- `hashes`, counting its calls. The state is the number of calls so far. -/
def counted (hashes : Hashes Id) : Hashes (StateM Nat) where
  sha512 x := fun made => (hashes.sha512 x, made + 1)
  sha3_512 x := fun made => (hashes.sha3_512 x, made + 1)

/-- `hashes`, failing its call number `n`. Calls are numbered from 0, over
both digest functions. -/
def failAt (n : Nat) (hashes : Hashes Id) : Hashes (StateT Nat Option) where
  sha512 x := fun made => if made = n then none else some (hashes.sha512 x, made + 1)
  sha3_512 x := fun made => if made = n then none else some (hashes.sha3_512 x, made + 1)

/-- The number of digest calls of a run under `counted`. -/
def calls {α : Type} (run : StateM Nat α) : Nat := (run.run 0).2

/-! ## The relations -/

/-- A run that can fail against the run that cannot: it fails, or it gives
the same value. -/
def failing : Related Option Id where
  rel x y := x = none ∨ x = some y
  pure _ := .inr rfl
  bind := by
    intro _ _ x y f g hx hf
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact hf y

/-- A run with a state and errors against the run that has neither: from
every state it ends in an error, or it returns the same value. -/
def throwing (ε σ : Type) : Related (EStateM ε σ) Id where
  rel x y := ∀ s, (∃ e s', x s = .error e s') ∨ ∃ s', x s = .ok y s'
  pure _ s := .inr ⟨s, rfl⟩
  bind := by
    intro _ _ x y f g hx hf s
    have unfolded : (x >>= f) s = match x s with
        | .ok a s' => f a s'
        | .error e s' => .error e s' := rfl
    rw [unfolded]
    rcases hx s with ⟨e, s', hx⟩ | ⟨s', hx⟩
    · rw [hx]
      exact .inl ⟨e, s', rfl⟩
    · rw [hx]
      exact hf y s'

/-- A counting run against the plain one: the count changes no value. -/
def counting : Related (StateM Nat) Id where
  rel x y := ∀ made, (x made).1 = y
  pure _ _ := rfl
  bind := by
    intro _ _ x y f g hx hf made
    show (f (x made).1 (x made).2).1 = g y
    rw [hx made]
    exact hf y _

/-- A run that fails call `n` against the run that counts. Started after
`made` calls, the counting run ends after `(y made).2`. The other run
fails exactly when call `n` lies between the two. Otherwise it returns the
same value and the same count. -/
def cutAt (n : Nat) : Related (StateT Nat Option) (StateM Nat) where
  rel x y := ∀ made, made ≤ (y made).2 ∧
    x made = if made ≤ n ∧ n < (y made).2 then none else some (y made)
  pure a made := ⟨Nat.le_refl _, by
    show some (a, made) = if made ≤ n ∧ n < made then none else some (a, made)
    rw [if_neg (by omega)]⟩
  bind := by
    intro _ _ x y f g hx hf made
    obtain ⟨first, hx⟩ := hx made
    obtain ⟨second, hf⟩ := hf (y made).1 (y made).2
    have left : (x >>= f) made = (x made).bind fun r => f r.1 r.2 := rfl
    have right : (y >>= g) made = g (y made).1 (y made).2 := rfl
    rw [left, right, hx]
    refine ⟨Nat.le_trans first second, ?_⟩
    by_cases early : made ≤ n ∧ n < (y made).2
    · rw [if_pos early, if_pos ⟨early.1, Nat.lt_of_lt_of_le early.2 second⟩]
      rfl
    · rw [if_neg early]
      show f (y made).1 (y made).2 = _
      rw [hf]
      by_cases late : (y made).2 ≤ n ∧ n < (g (y made).1 (y made).2).2
      · rw [if_pos late, if_pos ⟨Nat.le_trans first late.1, late.2⟩]
      · rw [if_neg late, if_neg (by omega)]

theorem failing_providers {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) : failing.Providers flaky hashes :=
  ⟨same.sha512, same.sha3_512⟩

theorem throwing_providers {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) : (throwing ε σ).Providers provider hashes :=
  ⟨same.sha512, same.sha3_512⟩

theorem counting_providers (hashes : Hashes Id) : counting.Providers (counted hashes) hashes :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem cutAt_providers (n : Nat) (hashes : Hashes Id) :
    (cutAt n).Providers (failAt n hashes) (counted hashes) := by
  have one (d : Digest64) (made : Nat) :
      made ≤ made + 1 ∧ (if made = n then none else some (d, made + 1)) =
        if made ≤ n ∧ n < made + 1 then none else some (d, made + 1) := by
    refine ⟨Nat.le_succ _, ?_⟩
    by_cases at_n : made = n
    · rw [if_pos at_n, if_pos (by omega)]
    · rw [if_neg at_n, if_neg (by omega)]
  exact ⟨fun _ made => one _ made, fun _ made => one _ made⟩

/-- What `cutAt` and `counting` say together about a whole run from the
first call. -/
theorem cut_run {α : Type} {n : Nat} {x : StateT Nat Option α} {c : StateM Nat α} {y : α}
    (cut : (cutAt n).rel x c) (silent : counting.rel c y) :
    x.run 0 = if n < calls c then none else some (y, calls c) := by
  have value : c 0 = (y, calls c) := Prod.ext (silent 0) rfl
  have run := (cut 0).2
  rw [value] at run
  rw [show x.run 0 = x 0 from rfl, run]
  by_cases reached : n < calls c
  · rw [if_pos reached, if_pos ⟨Nat.zero_le _, reached⟩]
  · rw [if_neg reached, if_neg fun h => reached h.2]

/-! ## Key setup -/

open Wire

namespace Xmss

variable {p : Profile}

/-- Equality of the whole signing block includes the secret seeds and
every node used for authentication paths. -/
theorem generate_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (prk : Digest64) (slot : V3.Slot p)
    (number : Fin (keys p.width)) :
    generate flaky prk slot number = none ∨
      generate flaky prk slot number = some (generate hashes prk slot number) :=
  generate_related failing (failing_providers same) prk slot number

theorem generate_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (prk : Digest64) (slot : V3.Slot p)
    (number : Fin (keys p.width)) (s : σ) :
    (∃ e s', generate provider prk slot number s = .error e s') ∨
      ∃ s', generate provider prk slot number s = .ok (generate hashes prk slot number) s' :=
  generate_related (throwing ε σ) (throwing_providers same) prk slot number s

theorem generate_failAt (hashes : Hashes Id) (n : Nat) (prk : Digest64) (slot : V3.Slot p)
    (number : Fin (keys p.width)) :
    (generate (failAt n hashes) prk slot number).run 0 =
      if n < calls (generate (counted hashes) prk slot number) then none
      else some (generate hashes prk slot number, calls (generate (counted hashes) prk slot number)) :=
  cut_run (generate_related (cutAt n) (cutAt_providers n hashes) prk slot number)
    (generate_related counting (counting_providers hashes) prk slot number)

end Xmss

namespace V3
namespace Instance

variable {p : Profile}

theorem derive_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (p : Profile) (master : Digest64) :
    derive flaky p master = none ∨ derive flaky p master = some (derive hashes p master) :=
  derive_related failing (failing_providers same) p master

theorem derive_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (p : Profile) (master : Digest64) (s : σ) :
    (∃ e s', derive provider p master s = .error e s') ∨
      ∃ s', derive provider p master s = .ok (derive hashes p master) s' :=
  derive_related (throwing ε σ) (throwing_providers same) p master s

theorem derive_failAt (hashes : Hashes Id) (n : Nat) (p : Profile) (master : Digest64) :
    (derive (failAt n hashes) p master).run 0 =
      if n < calls (derive (counted hashes) p master) then none
      else some (derive hashes p master, calls (derive (counted hashes) p master)) :=
  cut_run (derive_related (cutAt n) (cutAt_providers n hashes) p master)
    (derive_related counting (counting_providers hashes) p master)

theorem setup_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (inst : Instance p) (slot : Slot p) :
    inst.setup flaky slot = none ∨ inst.setup flaky slot = some (inst.setup hashes slot) :=
  setup_related failing (failing_providers same) inst slot

theorem setup_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (inst : Instance p) (slot : Slot p) (s : σ) :
    (∃ e s', inst.setup provider slot s = .error e s') ∨
      ∃ s', inst.setup provider slot s = .ok (inst.setup hashes slot) s' :=
  setup_related (throwing ε σ) (throwing_providers same) inst slot s

theorem setup_failAt (hashes : Hashes Id) (n : Nat) (inst : Instance p) (slot : Slot p) :
    (inst.setup (failAt n hashes) slot).run 0 =
      if n < calls (inst.setup (counted hashes) slot) then none
      else some (inst.setup hashes slot, calls (inst.setup (counted hashes) slot)) :=
  cut_run (setup_related (cutAt n) (cutAt_providers n hashes) inst slot)
    (setup_related counting (counting_providers hashes) inst slot)

/-- The outer option records a provider failure. The inner one is the
encoding result, which `root_correct` shows contains a key. -/
theorem root_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (inst : Instance p) :
    inst.root flaky = none ∨ inst.root flaky = some (inst.root hashes) :=
  root_related failing (failing_providers same) inst

theorem root_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (inst : Instance p) (s : σ) :
    (∃ e s', inst.root provider s = .error e s') ∨
      ∃ s', inst.root provider s = .ok (inst.root hashes) s' :=
  root_related (throwing ε σ) (throwing_providers same) inst s

theorem root_failAt (hashes : Hashes Id) (n : Nat) (inst : Instance p) :
    (inst.root (failAt n hashes)).run 0 =
      if n < calls (inst.root (counted hashes)) then none
      else some (inst.root hashes, calls (inst.root (counted hashes))) :=
  cut_run (root_related (cutAt n) (cutAt_providers n hashes) inst)
    (root_related counting (counting_providers hashes) inst)

end Instance

/-! ## The offline verifier -/

/-- **A failed call never changes the verdict.** With a provider that fails
or answers as `hashes` does, the verifier fails, or it returns exactly the
verdict of the run without failures: the same address, or the same
`invalid`. -/
theorem verify_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (publicKey ctx M signature : Bytes) :
    verify flaky publicKey ctx M signature = none ∨
      verify flaky publicKey ctx M signature = some (verify hashes publicKey ctx M signature) :=
  verify_related failing (failing_providers same) publicKey ctx M signature

/-- The same with a state and errors. From every state the verifier ends in
an error, or it returns the verdict of the run without failures. -/
theorem verify_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (publicKey ctx M signature : Bytes) (s : σ) :
    (∃ e s', verify provider publicKey ctx M signature s = .error e s') ∨
      ∃ s', verify provider publicKey ctx M signature s =
        .ok (verify hashes publicKey ctx M signature) s' :=
  verify_related (throwing ε σ) (throwing_providers same) publicKey ctx M signature s

/-- **A failed call is never passed over.** Fail call number `n` and no
other. The verifier fails exactly when the run without failures makes more
than `n` calls, so reaches that call. Otherwise it returns that run's
verdict and its number of calls. -/
theorem verify_failAt (hashes : Hashes Id) (n : Nat) (publicKey ctx M signature : Bytes) :
    (verify (failAt n hashes) publicKey ctx M signature).run 0 =
      if n < calls (verify (counted hashes) publicKey ctx M signature) then none
      else some (verify hashes publicKey ctx M signature,
        calls (verify (counted hashes) publicKey ctx M signature)) :=
  cut_run (verify_related (cutAt n) (cutAt_providers n hashes) publicKey ctx M signature)
    (verify_related counting (counting_providers hashes) publicKey ctx M signature)

namespace Compact

/-! ## One step and a whole history -/

/-- **A failed call never changes a step.** The step fails, with no verdict
and no state, or it returns exactly the verdict and the next state of the
run without failures. -/
theorem step_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (st : State) (ctx M payload : Bytes) :
    step flaky st ctx M payload = none ∨
      step flaky st ctx M payload = some (step hashes st ctx M payload) :=
  step_related failing (failing_providers same) st ctx M payload

theorem step_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (st : State) (ctx M payload : Bytes) (s : σ) :
    (∃ e s', step provider st ctx M payload s = .error e s') ∨
      ∃ s', step provider st ctx M payload s = .ok (step hashes st ctx M payload) s' :=
  step_related (throwing ε σ) (throwing_providers same) st ctx M payload s

theorem step_failAt (hashes : Hashes Id) (n : Nat) (st : State) (ctx M payload : Bytes) :
    (step (failAt n hashes) st ctx M payload).run 0 =
      if n < calls (step (counted hashes) st ctx M payload) then none
      else some (step hashes st ctx M payload,
        calls (step (counted hashes) st ctx M payload)) :=
  cut_run (step_related (cutAt n) (cutAt_providers n hashes) st ctx M payload)
    (step_related counting (counting_providers hashes) st ctx M payload)

/-- **A failed call never changes a replay.** The replay fails as a whole,
or it returns exactly the verdicts and the last state of the run without
failures. No part of a history comes back from a failed replay. -/
theorem replay_failing {flaky : Hashes Option} {hashes : Hashes Id}
    (same : FailsOrAnswers flaky hashes) (st : State) (ts : List Transaction) :
    replay flaky st ts = none ∨ replay flaky st ts = some (replay hashes st ts) :=
  replay_related failing (failing_providers same) st ts

theorem replay_throwing {ε σ : Type} {provider : Hashes (EStateM ε σ)} {hashes : Hashes Id}
    (same : ThrowsOrAnswers provider hashes) (st : State) (ts : List Transaction) (s : σ) :
    (∃ e s', replay provider st ts s = .error e s') ∨
      ∃ s', replay provider st ts s = .ok (replay hashes st ts) s' :=
  replay_related (throwing ε σ) (throwing_providers same) st ts s

theorem replay_failAt (hashes : Hashes Id) (n : Nat) (st : State) (ts : List Transaction) :
    (replay (failAt n hashes) st ts).run 0 =
      if n < calls (replay (counted hashes) st ts) then none
      else some (replay hashes st ts, calls (replay (counted hashes) st ts)) :=
  cut_run (replay_related (cutAt n) (cutAt_providers n hashes) st ts)
    (replay_related counting (counting_providers hashes) st ts)

/-- `IO` is a run with a state and errors, so `step_throwing` is about the
step the native driver runs. -/
example {provider : Hashes IO} {hashes : Hashes Id}
    (same : ThrowsOrAnswers (ε := IO.Error) (σ := IO.RealWorld) provider hashes) (st : State)
    (ctx M payload : Bytes) (world : IO.RealWorld) :
    (∃ e world', step provider st ctx M payload world = .error e world') ∨
      ∃ world', step provider st ctx M payload world =
        .ok (step hashes st ctx M payload) world' :=
  step_throwing same st ctx M payload world

end Compact
end V3
end Cylor.Crypto
