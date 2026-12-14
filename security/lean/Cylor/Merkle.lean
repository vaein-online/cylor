/- RFC 8391 §4.1. One block's public nodes or just its root. -/
import Cylor.Wots

namespace Cylor.Crypto.Xmss

open Wire

private def padH := toArray (be 64 1)
private def padPRF := toArray (be 64 3)

private inductive Address where
  | ltree (q : Wots.Leaf)
  | merkle

/-- Layer and tree are zero. Only an L-tree address has a leaf coordinate. -/
private def Address.bytes (a : Address) (level index : Nat) (selector : Fin 3) : ByteArray :=
  let (kind, leaf) := match a with
    | .ltree q => (1, q.val)
    | .merkle => (2, 0)
  toArray (be 12 0 ++ be 4 kind ++ be 4 leaf ++ be 4 level ++ be 4 index ++ be 4 selector.val)

variable {m : Type → Type} [Monad m] (hashes : Hashes m) (pub : Digest64)

/-- Algorithm 7. Address the pair by child height and parent index. -/
private def randHash (a : Address) (level index : Nat) (left right : Digest64) : m Digest64 := do
  let prf := fun s => hashes.sha512 (padPRF ++ pub.val ++ a.bytes level index s)
  let key ← prf 0
  let l ← prf 1
  let r ← prf 2
  hashes.sha512 (padH ++ key.val ++ masked left l ++ masked right r)

private def reduceLevel (q : Wots.Leaf) (level : Nat) {n : Nat} (xs : Vector Digest64 n) :
    m (Vector Digest64 ((n + 1) / 2)) :=
  digests fun i =>
    let left := xs[2*i.val]'(by omega)
    if h : 2*i.val + 1 < n then
      randHash hashes pub (.ltree q) level i.val left xs[2*i.val + 1]
    else pure left

/-- Algorithm 8. Carry any unpaired node unchanged to the next level.
The widths are 131, 66, 33, 17, 9, 5, 3, 2 and 1. -/
def ltree (q : Wots.Leaf) (pk : Wots.Elements) : m Digest64 := do
  let step := reduceLevel hashes pub q
  let a ← step 0 pk
  let b ← step 1 a
  let c ← step 2 b
  let d ← step 3 c
  let e ← step 4 d
  let f ← step 5 e
  let g ← step 6 f
  let h : Vector Digest64 1 ← step 7 g
  return h[0]

inductive Tree : Nat → Type where
  | leaf (value : Digest64) : Tree 0
  | branch {n : Nat} (value : Digest64) (left right : Tree n) : Tree (n+1)

def Tree.root {n : Nat} : Tree n → Digest64
  | .leaf x | .branch x _ _ => x

/-- Collect siblings from the root down. Reverse once for the wire. -/
def Tree.path {n : Nat} (tree : Tree n) (q : Wots.Leaf) : List Digest64 :=
  match tree with
  | .leaf _ => []
  | @branch k _ left right =>
    if q.val / 2^k % 2 = 0 then right.root :: left.path q
    else left.root :: right.path q

theorem Tree.path_length {n : Nat} (tree : Tree n) (q : Wots.Leaf) :
    (tree.path q).length = n := by
  induction tree with
  | leaf => rfl
  | branch _ _ _ ihl ihr => simp [path]; split <;> simp [ihl, ihr]

/-- The scheduler can evaluate siblings concurrently. The continuation
always takes the left child first, regardless of which finished first. -/
structure Schedule (m : Type → Type) where
  join : {α β : Type} → Nat → (Unit → m α) → (Unit → m α) → (α → α → m β) → m β

def serial : Schedule m where
  join _ l r next := l () >>= fun x => r () >>= fun y => next x y

/-- The only scheduler contract. In particular for the throwing relation
both children must succeed before their values can reach the join. -/
def Schedule.Sound {n : Type → Type} [Monad n] (jobs : Schedule m) (R : Related m n) :=
  ∀ {α β : Type} (level : Nat) {l r : Unit → m α} {l' r' : Unit → n α}
    {f : α → α → m β} {g : α → α → n β},
    R.rel (l ()) (l' ()) → R.rel (r ()) (r' ()) → (∀ x y, R.rel (f x y) (g x y)) →
      R.rel (jobs.join level l r f) (serial.join level l' r' g)

theorem serial_sound {n : Type → Type} [Monad n] (R : Related m n) :
    serial.Sound R := by
  intro α β level l r l' r' f g hl hr next
  exact R.bind hl fun x => R.bind hr (next x)

private theorem serial_join {α β : Type} (level : Nat) (l r : Unit → Id α) (f : α → α → Id β) :
    serial.join level l r f = f (l ()) (r ()) := rfl

/-- Construct the subtree at level n, index i. The bound covers every
WOTS+ address in the subtree, including its rightmost leaf. -/
private def buildWith (jobs : Schedule m) (sk : Digest64) {α : Nat → Type} (leaf : Digest64 → α 0)
    (root : ∀ {n}, α n → Digest64) (branch : ∀ {n}, Digest64 → α n → α n → α (n+1)) :
    (n i : Nat) → (i+1) * 2^n ≤ 2^20 → m (α n)
  | 0, i, bound => do
    let q : Wots.Leaf := ⟨i, by simpa only [Nat.pow_zero, Nat.mul_one] using bound⟩
    let pk ← Wots.publicKey hashes sk pub q
    return leaf (← ltree hashes pub q pk)
  | n+1, i, bound => do
    have last : (2*i+1+1) * 2^n ≤ 2^20 := by
      rw [Nat.pow_succ, Nat.mul_comm (2^n), ← Nat.mul_assoc, Nat.mul_comm (i+1),
        Nat.mul_add] at bound
      exact bound
    let left := fun _ : Unit => buildWith jobs sk leaf root branch n (2*i)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) last)
    let right := fun _ : Unit => buildWith jobs sk leaf root branch n (2*i+1) last
    jobs.join n left right fun l r => do
      let value ← randHash hashes pub .merkle n i (root l) (root r)
      return branch value l r

/-- Keep the entire block for authentication paths. -/
def buildUsing (jobs : Schedule m) (sk : Digest64) : (n i : Nat) → (i+1) * 2^n ≤ 2^20 → m (Tree n) :=
  buildWith hashes pub jobs sk Tree.leaf Tree.root Tree.branch

/-- When building a descriptor, keep only one completed left digest per
level while computing the corresponding right subtree. -/
def buildRootUsing (jobs : Schedule m) (sk : Digest64) : (n i : Nat) → (i+1) * 2^n ≤ 2^20 → m Digest64 :=
  buildWith (α := fun _ => Digest64) hashes pub jobs sk id id (fun value _ _ => value)

def build := buildUsing hashes pub serial
def buildRoot := buildRootUsing hashes pub serial

theorem buildRoot_eq (hashes : Hashes Id) (pub sk : Digest64)
    (n i : Nat) (bound : (i+1) * 2^n ≤ 2^20) :
    buildRoot hashes pub sk n i bound = (build hashes pub sk n i bound).root := by
  unfold buildRoot buildRootUsing build buildUsing
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [buildWith, serial_join, Id.bind_eq, Id.pure_eq, Tree.root, id_eq, ih]

/-- Algorithm 13, after WOTS+ reconstruction and L-tree compression.
The deepest sibling is used first. -/
def climb (q : Wots.Leaf) (node : Digest64) : List Digest64 → m Digest64
  | [] => pure node
  | sibling :: rest => do
    let child ← climb q node rest
    let index := q.val / 2^rest.length
    let join := randHash hashes pub .merkle rest.length (index / 2)
    if index % 2 = 0 then join child sibling else join sibling child

/-- For any deterministic provider, the sibling path computed at the
chosen leaf carries its compressed WOTS+ public key back to the root. -/
theorem climb_path (hashes : Hashes Id) (pub sk : Digest64) (q : Wots.Leaf)
    (n i : Nat) (bound : (i+1) * 2^n ≤ 2^20) (atIndex : q.val / 2^n = i) :
    let tree : Tree n := build hashes pub sk n i bound
    let node := ltree hashes pub q (Wots.publicKey hashes sk pub q)
    climb hashes pub q node (tree.path q) = tree.root := by
  unfold build buildUsing
  induction n generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at atIndex
    subst i
    rfl
  | succ n ih =>
    rw [Nat.pow_succ 2 n, ← Nat.div_div_eq_div_mul] at atIndex
    simp only [buildWith, serial_join, Id.bind_eq, Id.pure_eq, Tree.path, Tree.root]
    split
    · rename_i h
      simp only [climb, Tree.path_length, atIndex, h, if_true, Id.bind_eq]
      rw [ih (2*i) _ (by omega)]
      rfl
    · rename_i h
      simp only [climb, Tree.path_length, atIndex, if_neg h, Id.bind_eq]
      rw [ih (2*i+1) _ (by omega)]
      rfl

section Related

variable {n : Type → Type} [Monad n] (R : Related m n) {h : Hashes m} {k : Hashes n}
  (same : R.Providers h k)
include same

private theorem randHash_related (a : Address) (level index : Nat) (left right : Digest64) :
    R.rel (randHash h pub a level index left right) (randHash k pub a level index left right) :=
  R.bind (same.sha512 _) fun _ => R.bind (same.sha512 _) fun _ =>
    R.bind (same.sha512 _) fun _ => same.sha512 _

private theorem reduceLevel_related (q : Wots.Leaf) (level : Nat) {size : Nat}
    (xs : Vector Digest64 size) :
    R.rel (reduceLevel h pub q level xs) (reduceLevel k pub q level xs) := by
  refine digests_related R fun i => ?_
  dsimp only
  split
  · exact randHash_related pub R same _ _ _ _ _
  · exact R.pure _

theorem ltree_related (q : Wots.Leaf) (pk : Wots.Elements) :
    R.rel (ltree h pub q pk) (ltree k pub q pk) :=
  have level (l : Nat) {size : Nat} (xs : Vector Digest64 size) :=
    reduceLevel_related pub R same q l xs
  R.bind (level 0 _) fun _ => R.bind (level 1 _) fun _ => R.bind (level 2 _) fun _ =>
    R.bind (level 3 _) fun _ => R.bind (level 4 _) fun _ => R.bind (level 5 _) fun _ =>
      R.bind (level 6 _) fun _ => R.bind (level 7 _) fun _ => R.pure _

/-- Both traversals visit the same leaves and join the same subtrees,
whether the caller keeps the children or just the new root. -/
private theorem buildWith_related {jobs : Schedule m} (law : jobs.Sound R)
    (sk : Digest64) {α : Nat → Type} (leaf : Digest64 → α 0)
    (root : ∀ {n}, α n → Digest64) (branch : ∀ {n}, Digest64 → α n → α n → α (n+1))
    (level i : Nat) (bound : (i+1) * 2^level ≤ 2^20) :
    R.rel (buildWith h pub jobs sk leaf root branch level i bound)
      (buildWith k pub serial sk leaf root branch level i bound) := by
  induction level generalizing i with
  | zero =>
    exact R.bind (Wots.publicKey_related pub _ R same sk) fun pk =>
      R.bind (ltree_related pub R same _ pk) fun _ => R.pure _
  | succ level ih =>
    simp only [buildWith]
    exact law _ (ih _ _) (ih _ _) fun _ _ =>
      R.bind (randHash_related pub R same _ _ _ _ _) fun _ => R.pure _

theorem buildUsing_related {jobs : Schedule m} (law : jobs.Sound R)
    (sk : Digest64) (level i : Nat) (bound : (i+1) * 2^level ≤ 2^20) :
    R.rel (buildUsing h pub jobs sk level i bound) (build k pub sk level i bound) :=
  buildWith_related pub R same law sk Tree.leaf Tree.root Tree.branch level i bound

theorem buildRootUsing_related {jobs : Schedule m} (law : jobs.Sound R)
    (sk : Digest64) (level i : Nat) (bound : (i+1) * 2^level ≤ 2^20) :
    R.rel (buildRootUsing h pub jobs sk level i bound) (buildRoot k pub sk level i bound) :=
  buildWith_related (α := fun _ => Digest64) pub R same law sk id id (fun value _ _ => value)
    level i bound

theorem build_related (sk : Digest64) (level i : Nat) (bound : (i+1) * 2^level ≤ 2^20) :
    R.rel (build h pub sk level i bound) (build k pub sk level i bound) :=
  buildUsing_related pub R same (serial_sound R) sk level i bound

theorem buildRoot_related (sk : Digest64) (level i : Nat) (bound : (i+1) * 2^level ≤ 2^20) :
    R.rel (buildRoot h pub sk level i bound) (buildRoot k pub sk level i bound) :=
  buildRootUsing_related pub R same (serial_sound R) sk level i bound

theorem climb_related (q : Wots.Leaf) (node : Digest64) :
    ∀ path : List Digest64, R.rel (climb h pub q node path) (climb k pub q node path)
  | [] => R.pure node
  | _ :: rest => by
    refine R.bind (climb_related q node rest) fun child => ?_
    dsimp only
    split <;> exact randHash_related pub R same _ _ _ _ _

end Related

end Cylor.Crypto.Xmss
