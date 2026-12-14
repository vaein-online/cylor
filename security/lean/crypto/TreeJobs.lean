/- Only the two highest joins fan out. Siblings own no signer or store.
Wait for the worker even if our own half failed. -/
import Cylor.Failure

namespace Cylor.Crypto.Xmss

def siblings {α : Type} (left right : IO α) : IO (α × α) := do
  let worker ← IO.asTask left .dedicated
  let r ← right.toBaseIO
  let l ← IO.wait worker
  match l, r with
  | .ok x, .ok y => return (x, y)
  | .error e, _ | _, .error e => throw e

def fourWay (height : Nat) : Schedule IO where
  join level left right next :=
    if level + 2 ≥ height then do
      let pair ← siblings (left ()) (right ())
      next pair.1 pair.2
    else serial.join level left right next

/-- The native task primitives are opaque. Waiting returns the result
of running the submitted action in some world. No assumption about
completion order or the state in which a digest is evaluated. -/
def TaskResults : Prop :=
  ∀ {α : Type} (job : IO α) w, ∃ t s, IO.asTask job .dedicated w = .ok t s ∧
    ∀ w', ∃ start result finish s', job.toBaseIO start = .ok result finish ∧
      IO.wait t w' = .ok result s'

private theorem bindBase {α β : Type} {act : BaseIO α} {x : α} {s s' : IO.RealWorld}
    (ok : act s = .ok x s') (f : α → IO β) :
    (liftM act >>= f) s = f x s' := by
  show EStateM.bind (BaseIO.toEIO act) f s = _
  simp only [EStateM.bind, BaseIO.toEIO, ok]

theorem siblings_related (tasks : TaskResults) {α : Type} {l r : IO α} {x y : α}
    (hl : (throwing IO.Error IO.RealWorld).rel l x)
    (hr : (throwing IO.Error IO.RealWorld).rel r y) :
    (throwing IO.Error IO.RealWorld).rel (siblings l r) (x, y) := by
  intro world
  obtain ⟨t, s, started, wait⟩ := tasks l world
  unfold siblings
  rw [bindBase started]
  rcases hr s with ⟨e, w, h⟩ | ⟨w, h⟩
  · have ready : r.toBaseIO s = .ok (.error e) w := by simp [EIO.toBaseIO, h]
    obtain ⟨_, v, _, _, _, done⟩ := wait w
    rw [bindBase ready, bindBase done]
    cases v <;> exact .inl ⟨_, _, rfl⟩
  · have ready : r.toBaseIO s = .ok (.ok y) w := by simp [EIO.toBaseIO, h]
    obtain ⟨start, v, _, _, run, done⟩ := wait w
    rw [bindBase ready, bindBase done]
    rcases hl start with ⟨e, _, err⟩ | ⟨_, ok⟩
    · simp only [EIO.toBaseIO, err, EStateM.Result.ok.injEq] at run
      rw [← run.1]
      exact .inl ⟨_, _, rfl⟩
    · simp only [EIO.toBaseIO, ok, EStateM.Result.ok.injEq] at run
      rw [← run.1]
      exact .inr ⟨_, rfl⟩

theorem fourWay_sound (height : Nat) (tasks : TaskResults) :
    (fourWay height).Sound (throwing IO.Error IO.RealWorld) := by
  intro α β level l r l' r' f g hl hr next
  simp only [fourWay]
  split
  · exact (throwing IO.Error IO.RealWorld).bind (g := fun p => g p.1 p.2)
      (siblings_related tasks hl hr) fun p => next p.1 p.2
  · exact serial_sound _ level hl hr next

end Cylor.Crypto.Xmss
