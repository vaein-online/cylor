/-
Fixed-size wire objects. Each layout specifies a predicate on values, a
byte representation and an executable prefix reader. Both exact parsing
and the size of the representation are obligations of every constructor.
-/
import Cylor.Profile

namespace Cylor.Wire

structure Codec (α : Type) where
  size : Nat
  valid : α → Prop
  test : ∀ x, Decidable (valid x)
  put : α → Bytes
  read : Reader α
  read_iff : ∀ {input x rest}, read input = some (x, rest) ↔
    valid x ∧ input = put x ++ rest
  length : ∀ {x}, valid x → (put x).length = size

namespace Codec

attribute [instance] test

/-- Use this checked serializer at the boundary. The layout function
`put` alone assumes a valid value (in particular, integers must fit). -/
def encode (c : Codec α) (x : α) : Option Bytes :=
  if c.valid x then some (c.put x) else none

/-- Check the trusted size before reading any fields of a complete object. -/
def decode (c : Codec α) (input : Bytes) : Option α :=
  if input.length = c.size then finish c.read input else none

theorem consumed {c : Codec α} {input x rest} (h : c.read input = some (x, rest)) :
    c.valid x ∧ input = c.put x ++ rest ∧ input.length = c.size + rest.length := by
  obtain ⟨ok, rfl⟩ := c.read_iff.mp h
  exact ⟨ok, rfl, by rw [List.length_append, c.length ok]⟩

theorem encode_iff {c : Codec α} {x input} :
    c.encode x = some input ↔ c.valid x ∧ input = c.put x := by
  simp [encode, Option.ite_none_right_eq_some, eq_comm]

theorem decode_iff {c : Codec α} {x input} :
    c.decode input = some x ↔ c.encode x = some input := by
  rw [decode, Option.ite_none_right_eq_some, finish_iff, c.read_iff,
    List.append_nil, encode_iff]
  exact ⟨And.right, fun h => ⟨h.2 ▸ c.length h.1, h⟩⟩

theorem roundtrip {c : Codec α} {x} (ok : c.valid x) :
    (c.encode x).bind c.decode = some x := by
  rw [encode, if_pos ok, Option.some_bind, decode_iff, encode_iff]
  exact ⟨ok, rfl⟩

theorem accepted {c : Codec α} {input x} (h : c.decode input = some x) :
    c.valid x ∧ c.encode x = some input ∧ input.length = c.size := by
  have enc := decode_iff.mp h
  obtain ⟨ok, rfl⟩ := encode_iff.mp enc
  exact ⟨ok, enc, c.length ok⟩

def bytes (n : Nat) : Codec Bytes where
  size := n
  valid x := x.length = n
  test _ := inferInstance
  put := id
  read := readBytes n
  read_iff := readBytes_iff
  length h := h

def uint (w : UIntSize) : Codec Nat where
  size := w.bytes
  valid x := x < 256 ^ w.bytes
  test _ := inferInstance
  put := be w.bytes
  read := readUInt w
  read_iff := readUInt_iff
  length _ := be_length ..

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  size := a.size + b.size
  valid x := a.valid x.1 ∧ b.valid x.2
  test _ := inferInstance
  put x := a.put x.1 ++ b.put x.2
  read input := do
    let (x, tail) ← a.read input
    let (y, rest) ← b.read tail
    return ((x, y), rest)
  read_iff := by
    rintro input ⟨x, y⟩ rest
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Prod.exists, a.read_iff, b.read_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq, List.append_assoc]
    constructor
    · rintro ⟨_, _, ⟨hx, rfl⟩, _, _, ⟨hy, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨hx, hy⟩, rfl⟩
      exact ⟨_, _, ⟨hx, rfl⟩, _, _, ⟨hy, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  length h := by rw [List.length_append, a.length h.1, b.length h.2]

def many (c : Codec α) (n : Nat) : Codec (List α) where
  size := n * c.size
  valid xs := xs.length = n ∧ ∀ x ∈ xs, c.valid x
  test _ := inferInstance
  put xs := xs.flatMap c.put
  read := readMany c.read n
  read_iff := by
    intros
    rw [and_assoc]
    exact many_iff (encode := fun xs => xs.flatMap c.put) c.read_iff rfl (fun _ _ => rfl)
  length := by
    rintro xs ⟨rfl, ok⟩
    dsimp only
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at ok
      rw [List.flatMap_cons, List.length_append, c.length ok.1, ih ok.2,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- A literal contributes bytes but is never chosen by the decoded value. -/
def tagged (tag : Bytes) (c : Codec α) : Codec α where
  size := tag.length + c.size
  valid := c.valid
  test := c.test
  put x := tag ++ c.put x
  read input := do
    let (seen, tail) ← readBytes tag.length input
    if seen = tag then c.read tail else none
  read_iff := by
    intros
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Prod.exists, readBytes_iff,
      Option.ite_none_right_eq_some, c.read_iff, List.append_assoc]
    constructor
    · rintro ⟨_, _, ⟨_, rfl⟩, rfl, ok, rfl⟩
      exact ⟨ok, rfl⟩
    · rintro ⟨ok, rfl⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, rfl, ok, rfl⟩
  length h := by rw [List.length_append, c.length h]

def require (c : Codec α) (ok : α → Prop) [DecidablePred ok] : Codec α where
  size := c.size
  valid x := c.valid x ∧ ok x
  test _ := inferInstance
  put := c.put
  read input := do
    let (x, rest) ← c.read input
    if ok x then some (x, rest) else none
  read_iff := by
    intros
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Prod.exists, c.read_iff,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ⟨valid, eq⟩, h, rfl, rfl⟩
      exact ⟨⟨valid, h⟩, eq⟩
    · rintro ⟨⟨valid, h⟩, eq⟩
      exact ⟨_, _, ⟨valid, eq⟩, h, rfl, rfl⟩
  length h := c.length h.1

/-- Give the fields of a layout names without changing its bytes. -/
def record (c : Codec α) (make : α → β) (fields : β → α)
    (left : ∀ a, fields (make a) = a) (right : ∀ b, make (fields b) = b) : Codec β where
  size := c.size
  valid x := c.valid (fields x)
  test _ := inferInstance
  put x := c.put (fields x)
  read input := (c.read input).map fun (a, rest) => (make a, rest)
  read_iff := by
    intro input x rest
    simp only [Option.map_eq_some', Prod.exists, c.read_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a, _, h, rfl, rfl⟩
      rwa [left]
    · intro h
      exact ⟨_, _, h, right x, rfl⟩
  length h := c.length h

end Codec
end Cylor.Wire
