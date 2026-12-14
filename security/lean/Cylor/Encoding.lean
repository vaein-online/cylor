/-
Spec §3, canonical encodings: `U32`, `U64`, `B`, `F`.
Result: the framing `F` can be read back in exactly one way.
-/
namespace Cylor

abbrev Byte := Fin 256
abbrev Bytes := List Byte

/-- `be k n` is `n` in `k` big-endian bytes. Spec: `U32 = be 4`, `U64 = be 8`. -/
def be : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => be k (n / 256) ++ [⟨n % 256, Nat.mod_lt _ (by decide)⟩]

theorem be_length (k n : Nat) : (be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [be, ih]

/-- Two numbers that fit in `k` bytes and encode alike are equal. -/
theorem be_inj (k : Nat) : ∀ n m, n < 256 ^ k → m < 256 ^ k → be k n = be k m → n = m := by
  induction k with
  | zero => intro n m hn hm _; simp at hn hm; omega
  | succ k ih =>
    intro n m hn hm h
    simp only [be] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [be_length])
    rw [Nat.pow_succ] at hn hm
    have hq := ih _ _ (Nat.div_lt_of_lt_mul (by omega)) (Nat.div_lt_of_lt_mul (by omega)) h1
    have hr : n % 256 = m % 256 := by simpa using h2
    omega

/-- A byte string whose length can be written in a `U64`. -/
def Fits (x : Bytes) : Prop := x.length < 256 ^ 8

/-- Spec: `B(x) = U64(byte_length(x)) || x`. -/
def B (x : Bytes) : Bytes := be 8 x.length ++ x

/-- `B` is self-delimiting: what follows it cannot be confused with its content. -/
theorem B_append_inj {x y s t : Bytes} (hx : Fits x) (hy : Fits y)
    (h : B x ++ s = B y ++ t) : x = y ∧ s = t := by
  simp only [B, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [be_length])
  have hlen := be_inj 8 _ _ hx hy h1
  exact List.append_inj h2 hlen

/-- The fields of `F`, each wrapped in `B`. -/
def fields : List Bytes → Bytes
  | [] => []
  | x :: xs => B x ++ fields xs

/-- The last field can be a whole document. Share its tail instead of
copying the bytes to append an empty list. -/
private def shareLast : List Bytes → Bytes
  | [] => []
  | [x] => B x
  | x :: y :: xs => B x ++ shareLast (y :: xs)

@[csimp] theorem fields_eq_shareLast : fields = shareLast := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [fields, shareLast]
    | cons y ys => rw [fields, shareLast, ih]

/-- ASCII `cylor-slot-v3`. -/
def marker : Bytes := [99, 121, 108, 111, 114, 45, 115, 108, 111, 116, 45, 118, 51]

/-- Spec: `F(label, x1, …, xn) = B(marker) || B(label) || U32(n) || B(x1) || … || B(xn)`. -/
def F (label : Bytes) (xs : List Bytes) : Bytes :=
  B marker ++ (B label ++ (be 4 xs.length ++ fields xs))

theorem fields_inj : ∀ (xs ys : List Bytes), xs.length = ys.length →
    (∀ x ∈ xs, Fits x) → (∀ y ∈ ys, Fits y) → fields xs = fields ys → xs = ys := by
  intro xs
  induction xs with
  | nil => intro ys hl _ _ _; cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro ys hl hx hy h
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [fields] at h
      obtain ⟨h1, h2⟩ := B_append_inj (hx x (by simp)) (hy y (by simp)) h
      have := ih ys (by simpa using hl) (fun a ha => hx a (by simp [ha]))
        (fun a ha => hy a (by simp [ha])) h2
      rw [h1, this]

/-- **Canonical framing.** Equal outputs of `F` come from equal labels and equal fields. -/
theorem F_inj {l l' : Bytes} {xs xs' : List Bytes}
    (hl : Fits l) (hl' : Fits l') (hn : xs.length < 256 ^ 4) (hn' : xs'.length < 256 ^ 4)
    (hx : ∀ x ∈ xs, Fits x) (hx' : ∀ x ∈ xs', Fits x)
    (h : F l xs = F l' xs') : l = l' ∧ xs = xs' := by
  simp only [F] at h
  have h := List.append_cancel_left h
  obtain ⟨h1, h2⟩ := B_append_inj hl hl' h
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [be_length])
  have hlen := be_inj 4 _ _ hn hn' h3
  exact ⟨h1, fields_inj _ _ hlen hx hx' h4⟩

end Cylor
