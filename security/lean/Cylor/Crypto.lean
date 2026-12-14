import Init.Data.Vector.Lemmas

/-
The hash provider supplies only fixed-size digests. The same definitions
run with pure parameters (Id) or with a fallible provider (IO).
-/
namespace Cylor.Crypto

abbrev Digest64 := { bytes : ByteArray // bytes.size = 64 }

def digest? (bytes : ByteArray) : Option Digest64 :=
  if h : bytes.size = 64 then some ⟨bytes, h⟩ else none

def masked (x mask : Digest64) : ByteArray := Id.run do
  let mut out := ByteArray.mkEmpty 64
  for h : i in [:64] do
    out := out.push (x.val[i]'(by rw [x.property]; exact h.2) ^^^
      mask.val[i]'(by rw [mask.property]; exact h.2))
  return out

/-- Compute a fixed number of digests in index order and propagate failures. -/
def digests {m : Type → Type} [Monad m] {size : Nat}
    (f : Fin size → m Digest64) : m (Vector Digest64 size) := go size (Nat.le_refl _)
where
  go : (n : Nat) → n ≤ size → m (Vector Digest64 n)
    | 0, _ => pure (Vector.mkEmpty size)
    | n+1, h => do
      let xs ← go n (Nat.le_of_succ_le h)
      return xs.push (← f ⟨n, h⟩)

theorem digests_get {size : Nat} (f : Fin size → Id Digest64) (i : Nat) (h : i < size) :
    (show Vector Digest64 size from digests f)[i] = f ⟨i, h⟩ := by
  suffices ∀ n (hn : n ≤ size) (hi : i < n),
      (show Vector Digest64 n from digests.go f n hn)[i] = f ⟨i, h⟩ from
    this size (Nat.le_refl _) h
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hi
    simp only [digests.go, Id.bind_eq, Id.pure_eq]
    by_cases lt : i < n
    · rw [Vector.getElem_push_lt lt, ih]
    · obtain rfl : i = n := by omega
      rw [Vector.getElem_push_last]

structure Hashes (m : Type → Type) where
  sha512 : ByteArray → m Digest64
  sha3_512 : ByteArray → m Digest64

namespace Hashes

variable {m : Type → Type} [Monad m] (hashes : Hashes m)

private def pad (key : ByteArray) (mask : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.mkEmpty 128
  for b in key do
    out := out.push (b ^^^ mask)
  for _ in [key.size:128] do
    out := out.push mask
  return out

/-- RFC 2104 with SHA-512's 128-byte block and no truncation. -/
def hmac (key message : ByteArray) : m Digest64 := do
  let k ← if key.size > 128 then do pure (← hashes.sha512 key).val else pure key
  let inner ← hashes.sha512 (pad k 0x36 ++ message)
  hashes.sha512 (pad k 0x5c ++ inner.val)

/-- RFC 5869 §2.2. An empty salt pads to the same block as 64 zero bytes. -/
def extract (salt ikm : ByteArray) : m Digest64 :=
  hashes.hmac salt ikm

private def block (prk info prev : ByteArray) (counter : UInt8) : m Digest64 :=
  hashes.hmac prk ((prev ++ info).push counter)

/-- V3 always takes exactly T(1). -/
def expand64 (prk : Digest64) (info : ByteArray) : m Digest64 :=
  hashes.block prk.val info .empty 1

/-- RFC 5869 §2.3. Reject invalid parameters before computing any blocks.
Provider failures travel through m, independently of parameter rejection. -/
def expand (prk info : ByteArray) (length : Nat) : m (Option ByteArray) := do
  if prk.size < 64 || length > 255 * 64 then return none
  let mut prev := ByteArray.empty
  let mut out := ByteArray.mkEmpty length
  for i in [0:(length + 63) / 64] do
    prev := (← hashes.block prk info prev (i+1).toUInt8).val
    out := out ++ prev.extract 0 (min 64 (length - out.size))
  return some out

end Hashes

/-! ## The same definition under two providers

Everything built on `Hashes` is written once, for any monad. `Related` is
what such a definition keeps: a relation between a run in `m` and a run in
`n` that holds for equal values and survives sequencing. Each definition
gets one lemma, named `…_related`. Choosing the relation gives the result:
"fails or gives the same value" for a provider that can fail. -/

/-- A relation between runs in two monads that `pure` and `bind` keep. -/
structure Related (m n : Type → Type) [Monad m] [Monad n] where
  rel : {α : Type} → m α → n α → Prop
  pure : ∀ {α : Type} (a : α), rel (Pure.pure a) (Pure.pure a)
  bind : ∀ {α β : Type} {x : m α} {y : n α} {f : α → m β} {g : α → n β},
    rel x y → (∀ a, rel (f a) (g a)) → rel (x >>= f) (y >>= g)

/-- In lawful monads, mapping a pure function is a bind followed by pure. -/
theorem Related.map {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (R : Related m n) {α β : Type} (f : α → β) {x : m α} {y : n α} (same : R.rel x y) :
    R.rel (f <$> x) (f <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact R.bind same fun _ => R.pure _

/-- Two providers whose answers to the same input are related. -/
structure Related.Providers {m n : Type → Type} [Monad m] [Monad n] (R : Related m n)
    (h : Hashes m) (k : Hashes n) : Prop where
  sha512 : ∀ x, R.rel (h.sha512 x) (k.sha512 x)
  sha3_512 : ∀ x, R.rel (h.sha3_512 x) (k.sha3_512 x)

theorem digests_related {m n : Type → Type} [Monad m] [Monad n] (R : Related m n) {size : Nat}
    {f : Fin size → m Digest64} {g : Fin size → n Digest64} (same : ∀ i, R.rel (f i) (g i)) :
    R.rel (digests f) (digests g) := by
  suffices ∀ k (hk : k ≤ size), R.rel (digests.go f k hk) (digests.go g k hk) from this size _
  intro k
  induction k with
  | zero => exact fun _ => R.pure _
  | succ k ih => exact fun hk => R.bind (ih _) fun _ => R.bind (same _) fun _ => R.pure _

/-- Walk the same list in order. The two loops have the same reversed
prefix whenever they continue to the next element. -/
theorem mapM_related {m n : Type → Type} [Monad m] [Monad n] (R : Related m n)
    {α β : Type} {f : α → m β} {g : α → n β} (same : ∀ a, R.rel (f a) (g a)) (xs : List α) :
    R.rel (xs.mapM f) (xs.mapM g) := by
  suffices ∀ acc, R.rel (List.mapM.loop f xs acc) (List.mapM.loop g xs acc) from this []
  induction xs with
  | nil => exact fun acc => R.pure acc.reverse
  | cons a _ ih => exact fun acc => R.bind (same a) fun b => ih (b :: acc)

namespace Hashes

variable {m n : Type → Type} [Monad m] [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k)
include same

theorem hmac_related (key message : ByteArray) :
    R.rel (h.hmac key message) (k.hmac key message) := by
  unfold hmac
  dsimp only
  split
  case' isTrue => refine R.bind (same.sha512 _) fun _ => ?_
  all_goals
    exact R.bind (R.pure _) fun _ => R.bind (same.sha512 _) fun _ => same.sha512 _

theorem extract_related (salt ikm : ByteArray) :
    R.rel (h.extract salt ikm) (k.extract salt ikm) :=
  hmac_related R same salt ikm

theorem expand64_related (prk : Digest64) (info : ByteArray) :
    R.rel (h.expand64 prk info) (k.expand64 prk info) :=
  hmac_related R same _ _

end Hashes

end Cylor.Crypto
