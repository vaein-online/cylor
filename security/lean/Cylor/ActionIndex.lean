/-
A persistent 2–3 tree for signed identifiers. One search either reads a
binding or installs it if absent. The counters count whole-key comparisons
and new tree constructors, even when Lean can recycle an unshared node.
-/
import Cylor.Encoding

namespace Cylor.ActionIndex

variable {β : Type}

-- Compare in wire order, stopping at the first unequal byte or list end.
def order : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if y < x then .gt else order xs ys

private theorem order_spec (a b : Bytes) :
    match order a b with
    | .lt => a < b
    | .eq => a = b
    | .gt => b < a := by
  induction a generalizing b with
  | nil => cases b <;> simp only [order]; exact .nil ..
  | cons x xs ih =>
    cases b with
    | nil => exact .nil ..
    | cons y ys =>
      simp only [order]
      by_cases xy : x < y
      · rw [if_pos xy]
        exact .head _ _ xy
      rw [if_neg xy]
      by_cases yx : y < x
      · rw [if_pos yx]
        exact .head _ _ yx
      rw [if_neg yx]
      have e : x = y := Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt yx) (Nat.le_of_not_gt xy))
      have h := ih ys
      cases o : order xs ys <;> rw [o] at h
      · exact .tail xy yx h
      · rw [e, show xs = ys from h]
      · exact .tail yx xy h

private theorem trans {a b c : Bytes} (h : a < b) (i : b < c) : a < c :=
  List.lt_trans Fin.lt_trans (by intros; omega) h i

private theorem ne {a b : Bytes} (h : a < b) : a ≠ b :=
  fun e => List.lt_irrefl (fun x : Byte => Fin.lt_irrefl x) b (e ▸ h)

inductive Tree (β : Type) where
  | empty
  | two (left : Tree β) (key : Bytes) (value : β) (right : Tree β)
  | three (left : Tree β) (a : Bytes) (x : β) (middle : Tree β) (b : Bytes) (y : β)
      (right : Tree β)

def Tree.size : Tree β → Nat
  | .empty => 0
  | .two l _ _ r => l.size + 1 + r.size
  | .three l _ _ m _ _ r => l.size + 1 + m.size + 1 + r.size

/-- In-order traversal for inspecting a checkpoint. Never called by search. -/
def Tree.entries : Tree β → List (Bytes × β) → List (Bytes × β)
  | .empty, tail => tail
  | .two l k v r, tail => l.entries ((k, v) :: r.entries tail)
  | .three l a x m b y r, tail => l.entries ((a, x) :: m.entries ((b, y) :: r.entries tail))

-- A split hands the parent two subtrees and their separator. Only the
-- root needs to make a new level when it receives a split.
inductive Change (β : Type) where
  | keep (prior : Option β)
  | put (tree : Tree β)
  | split (left : Tree β) (key : Bytes) (value : β) (right : Tree β)

structure Work (β : Type) where
  change : Change β
  comparisons : Nat
  nodes : Nat

-- Construct one replacement, or two when a full parent itself splits.
-- On a hit there is no reconstruction on the way back up.
@[inline] private def rise (w : Work β) (cost : Nat) (replace : Tree β → Tree β)
    (divide : Tree β → Bytes → β → Tree β → Change β) : Work β :=
  let c := w.comparisons + cost
  match w.change with
  | .keep old => ⟨.keep old, c, w.nodes⟩
  | .put t => ⟨.put (replace t), c, w.nodes + 1⟩
  | .split l k v r =>
    let next := divide l k v r
    ⟨next, c, w.nodes + (match next with | .split .. => 2 | _ => 1)⟩

/-- Passing none requests a lookup. Some v installs v only on a miss. -/
def Tree.search (k : Bytes) (request : Option β) : Tree β → Work β
  | .empty => match request with
    | none => ⟨.keep none, 0, 0⟩
    | some v => ⟨.split .empty k v .empty, 0, 0⟩
  | .two l a x r =>
    match order k a with
    | .eq => ⟨.keep (some x), 1, 0⟩
    | .lt => rise (l.search k request) 1 (fun t => .two t a x r)
        (fun u p z v => .put (.three u p z v a x r))
    | .gt => rise (r.search k request) 1 (fun t => .two l a x t)
        (fun u p z v => .put (.three l a x u p z v))
  | .three l a x m b y r =>
    match order k a with
    | .eq => ⟨.keep (some x), 1, 0⟩
    | .lt => rise (l.search k request) 1 (fun t => .three t a x m b y r)
        (fun u p z v => .split (.two u p z v) a x (.two m b y r))
    | .gt =>
      match order k b with
      | .eq => ⟨.keep (some y), 2, 0⟩
      | .lt => rise (m.search k request) 2 (fun t => .three l a x t b y r)
          (fun u p z v => .split (.two l a x u) p z (.two v b y r))
      | .gt => rise (r.search k request) 2 (fun t => .three l a x m b y t)
          (fun u p z v => .split (.two l a x m) b y (.two u p z v))

/-! Every subtree describes a function on an open interval. Child heights
are equal. The bounds and function exist only in proofs. -/

private def Above (lo : Option Bytes) (k : Bytes) : Prop :=
  ∀ a, lo = some a → a < k

private def Below (hi : Option Bytes) (k : Bytes) : Prop :=
  ∀ b, hi = some b → k < b

private theorem isAbove {a k : Bytes} (h : a < k) : Above (some a) k := by
  simpa [Above] using h

private theorem isBelow {k b : Bytes} (h : k < b) : Below (some b) k := by
  simpa [Below] using h

private inductive Rep (f : Bytes → Option β) : Option Bytes → Option Bytes → Nat → Tree β → Prop
  | empty (miss : ∀ k, Above lo k → Below hi k → f k = none) : Rep f lo hi 0 .empty
  | two (low : Above lo a) (high : Below hi a) (atA : f a = some x)
      (left : Rep f lo (some a) h l) (right : Rep f (some a) hi h r) :
      Rep f lo hi (h+1) (.two l a x r)
  | three (low : Above lo a) (ab : a < b) (high : Below hi b)
      (atA : f a = some x) (atB : f b = some y)
      (left : Rep f lo (some a) h l) (middle : Rep f (some a) (some b) h m)
      (right : Rep f (some b) hi h r) :
      Rep f lo hi (h+1) (.three l a x m b y r)

variable {f : Bytes → Option β} {lo hi : Option Bytes} {h : Nat} {t : Tree β}
  {k : Bytes} {req : Option β}

private theorem Rep.capacity (rep : Rep f lo hi h t) : 2^h ≤ t.size + 1 := by
  induction rep with
  | empty => exact Nat.le_refl 1
  | two | three => simp only [Tree.size, Nat.pow_succ]; omega

private def update (f : Bytes → Option β) (k : Bytes) (req : Option β) (q : Bytes) :=
  if q = k then (f k).or req else f q

private theorem unchanged {a : Bytes} {x : β} (ha : f a = some x) (diff : a ≠ k) :
    update f k req a = some x := by simp [update, diff, ha]

private theorem Rep.outside (rep : Rep f lo hi h t) (out : Above lo k → Below hi k → False) :
    Rep (update f k req) lo hi h t := by
  induction rep with
  | empty miss =>
    refine .empty fun q l r => ?_
    have diff : q ≠ k := by rintro rfl; exact out l r
    simp [update, diff, miss q l r]
  | @two _ a _ _ _ _ _ low high ha _ _ il ir =>
    have diff : a ≠ k := by rintro rfl; exact out low high
    exact .two low high (unchanged ha diff)
      (il fun l r => out l fun _ e => trans (r _ rfl) (high _ e))
      (ir fun l r => out (fun _ e => trans (low _ e) (l _ rfl)) r)
  | @three _ a b _ _ _ _ _ _ _ low ab high ha hb _ _ _ il im ir =>
    have da : a ≠ k := by rintro rfl; exact out low fun _ e => trans ab (high _ e)
    have db : b ≠ k := by rintro rfl; exact out (fun _ e => trans (low _ e) ab) high
    exact .three low ab high (unchanged ha da) (unchanged hb db)
      (il fun l r => out l fun _ e => trans (r _ rfl) (trans ab (high _ e)))
      (im fun l r => out (fun _ e => trans (low _ e) (l _ rfl))
        (fun _ e => trans (r _ rfl) (high _ e)))
      (ir fun l r => out (fun _ e => trans (trans (low _ e) ab) (l _ rfl)) r)

private def Changed (f : Bytes → Option β) (lo hi : Option Bytes) (h : Nat) :
    Change β → Prop
  | .keep _ => False
  | .put t => Rep f lo hi h t
  | .split l p z r => Rep f lo hi (h+1) (.two l p z r)

private structure Correct (f : Bytes → Option β) (lo hi : Option Bytes) (h : Nat)
    (k : Bytes) (req : Option β) (w : Work β) : Prop where
  comparisons : w.comparisons ≤ 2*h
  nodes : w.nodes ≤ 2*h
  result : match w.change with
    | .keep old => old = f k ∧ (f k = none → req = none) ∧ w.nodes = 0
    | other => f k = none ∧ req ≠ none ∧ Changed (update f k req) lo hi h other

-- Factor out the accounting common to the five possible descents.
private theorem Correct.rise {lo' hi' : Option Bytes} {w : Work β} {cost : Nat}
    (ok : Correct f lo hi h k req w) (charge : cost ≤ 2)
    {replace : Tree β → Tree β} {divide : Tree β → Bytes → β → Tree β → Change β}
    (put : ∀ t, Rep (update f k req) lo hi h t →
      Rep (update f k req) lo' hi' (h+1) (replace t))
    (split : ∀ u p z v, Rep (update f k req) lo hi (h+1) (.two u p z v) →
      Changed (update f k req) lo' hi' (h+1) (divide u p z v)) :
    Correct f lo' hi' (h+1) k req (ActionIndex.rise w cost replace divide) := by
  rcases w with ⟨c, i, n⟩
  rcases ok with ⟨ci, cn, result⟩
  simp only at ci cn
  cases c with
  | keep => exact ⟨by simp [ActionIndex.rise]; omega, Nat.le_trans cn (by omega), result⟩
  | put t =>
    exact ⟨by simp [ActionIndex.rise]; omega, by simp [ActionIndex.rise]; omega,
      result.1, result.2.1, put t result.2.2⟩
  | split u p z v =>
    have next := split u p z v result.2.2
    cases e : divide u p z v <;> rw [e] at next
    · exact False.elim next
    all_goals
      simp only [ActionIndex.rise, e]
      exact ⟨by simp; omega, by simp; omega, result.1, result.2.1, next⟩

private theorem hit {x : β} {cost : Nat} (hk : f k = some x) (c : cost ≤ 2) :
    Correct f lo hi (h+1) k req ⟨.keep (some x), cost, 0⟩ :=
  ⟨Nat.le_trans c (by omega), Nat.zero_le _, hk.symm, by simp [hk], rfl⟩

private theorem incompatible {a b : Bytes} (ab : a < b) (ba : b < a) : False :=
  ne (trans ab ba) rfl

private theorem Rep.search (rep : Rep f lo hi h t) (low : Above lo k) (high : Below hi k) :
    Correct f lo hi h k req (t.search k req) := by
  induction rep with
  | empty miss =>
    have hk := miss k low high
    cases req with
    | none => exact ⟨Nat.le_refl _, Nat.le_refl _, hk.symm, fun _ => rfl, rfl⟩
    | some z =>
      refine ⟨Nat.le_refl _, Nat.le_refl _, hk, by simp, ?_⟩
      refine Rep.two low high (by simp [update, hk]) ?_ ?_
      · refine .empty fun q l r => ?_
        simp [update, ne (r _ rfl), miss q l (fun _ e => trans (r _ rfl) (high _ e))]
      · refine .empty fun q l r => ?_
        simp [update, (ne (l _ rfl)).symm, miss q (fun _ e => trans (low _ e) (l _ rfl)) r]
  | @two lo a hi x h l r al ah ha left right il ir =>
    have cmp := order_spec k a
    rw [Tree.search]
    cases e : order k a <;> rw [e] at cmp <;> dsimp only at cmp ⊢
    · have ra := right.outside (req := req) (fun l _ => incompatible cmp (l _ rfl))
      have atA := unchanged (req := req) ha (ne cmp).symm
      apply (il low (isBelow cmp)).rise (by decide)
      · exact fun _ child => .two al ah atA child ra
      · intro u p z v child
        cases child with
        | two pl ph hp u' v' => exact Rep.three pl (ph _ rfl) ah hp atA u' v' ra
    · exact hit (cmp ▸ ha) (by decide)
    · have la := left.outside (req := req) (fun _ r => incompatible cmp (r _ rfl))
      have atA := unchanged (req := req) ha (ne cmp)
      apply (ir (isAbove cmp) high).rise (by decide)
      · exact fun _ child => .two al ah atA la child
      · intro u p z v child
        cases child with
        | two pl ph hp u' v' => exact Rep.three al (pl _ rfl) ph atA hp la u' v'
  | @three lo a b hi x y h l m r al ab bh ha hb left middle right il im ir =>
    have cmp := order_spec k a
    rw [Tree.search]
    cases e : order k a <;> rw [e] at cmp <;> dsimp only at cmp ⊢
    · have kb := trans cmp ab
      have ma := middle.outside (req := req) (fun l _ => incompatible cmp (l _ rfl))
      have rb := right.outside (req := req) (fun l _ => incompatible kb (l _ rfl))
      have atA := unchanged (req := req) ha (ne cmp).symm
      have atB := unchanged (req := req) hb (ne kb).symm
      apply (il low (isBelow cmp)).rise (by decide)
      · exact fun _ child => .three al ab bh atA atB child ma rb
      · exact fun _ _ _ _ child => Rep.two al (fun _ e => trans ab (bh _ e)) atA
          child (.two (isAbove ab) bh atB ma rb)
    · exact hit (cmp ▸ ha) (by decide)
    · have la := left.outside (req := req) (fun _ r => incompatible cmp (r _ rfl))
      have atA := unchanged (req := req) ha (ne cmp)
      have cmp' := order_spec k b
      cases e' : order k b <;> rw [e'] at cmp' <;> dsimp only at cmp' ⊢
      · have rb := right.outside (req := req) (fun l _ => incompatible cmp' (l _ rfl))
        have atB := unchanged (req := req) hb (ne cmp').symm
        apply (im (isAbove cmp) (isBelow cmp')).rise (by decide)
        · exact fun _ child => .three al ab bh atA atB la child rb
        · intro u p z v child
          cases child with
          | two pl ph hp u' v' =>
            exact Rep.two (fun _ e => trans (al _ e) (pl _ rfl))
              (fun _ e => trans (ph _ rfl) (bh _ e)) hp
              (.two al (isBelow (pl _ rfl)) atA la u')
              (.two (isAbove (ph _ rfl)) bh atB v' rb)
      · exact hit (cmp' ▸ hb) (by decide)
      · have mb := middle.outside (req := req) (fun _ r => incompatible cmp' (r _ rfl))
        have atB := unchanged (req := req) hb (ne cmp')
        apply (ir (isAbove cmp') high).rise (by decide)
        · exact fun _ child => .three al ab bh atA atB la mb child
        · exact fun _ _ _ _ child => Rep.two (fun _ e => trans (al _ e) ab) bh atB
            (.two al (isBelow ab) atA la mb) child

structure Answer (β : Type) where
  prior : Option β
  root : Tree β
  comparisons : Nat
  nodes : Nat

def Tree.run (t : Tree β) (k : Bytes) (req : Option β) : Answer β :=
  let w := t.search k req
  match w.change with
  | .keep prior => ⟨prior, t, w.comparisons, w.nodes⟩
  | .put next => ⟨none, next, w.comparisons, w.nodes⟩
  | .split l p z r => ⟨none, .two l p z r, w.comparisons, w.nodes + 1⟩

private theorem Rep.run (rep : Rep f none none h t) (k : Bytes) (req : Option β) :
    let a := t.run k req
    a.prior = f k ∧ (∃ h', Rep (update f k req) none none h' a.root) ∧
      a.comparisons ≤ 2*h ∧ a.nodes ≤ 2*h + 1 ∧
      (req = none ∨ f k ≠ none → a.root = t ∧ a.nodes = 0) := by
  obtain ⟨ci, cn, result⟩ := rep.search (req := req) (k := k)
    (by simp [Above]) (by simp [Below])
  simp only [Tree.run]
  cases e : t.search k req with
  | mk change i n =>
    rw [e] at ci cn result
    simp only at ci cn
    cases change with
    | keep old =>
      obtain ⟨eq, miss, zero⟩ := result
      have same : update f k req = f := by
        funext q
        by_cases diff : q = k
        · subst q
          cases hk : f k with
          | none => simp [update, miss hk, hk]
          | some => simp [update, hk]
        · simp [update, diff]
      rw [same]
      exact ⟨eq, ⟨h, rep⟩, ci, by simp; omega, fun _ => ⟨rfl, zero⟩⟩
    | put =>
      exact ⟨result.1.symm, ⟨h, result.2.2⟩, ci, by simp; omega,
        by simp [result.1, result.2.1]⟩
    | split =>
      exact ⟨result.1.symm, ⟨h+1, result.2.2⟩, ci, by simp; omega,
        by simp [result.1, result.2.1]⟩

/-- The proof is erased. Saving an index retains only its root. -/
structure Index (β : Type) where
  root : Tree β
  valid : ∃ f h, Rep f none none h root

namespace Index

def empty : Index β :=
  ⟨.empty, fun _ => none, 0, .empty fun _ _ _ => rfl⟩

def lookup (s : Index β) (k : Bytes) : Option β :=
  (s.root.run k none).prior

/-- Return the old value and the index with this key permanently bound.
There is just one descent even on a miss. -/
def install (s : Index β) (k : Bytes) (v : β) : Option β × Index β :=
  let a := s.root.run k (some v)
  (a.prior, ⟨a.root, by
    obtain ⟨f, _, rep⟩ := s.valid
    exact ⟨_, (rep.run k (some v)).2.1⟩⟩)

@[simp] theorem lookup_empty (k : Bytes) : (empty : Index β).lookup k = none := rfl

private theorem read {s : Index β} (rep : Rep f none none h s.root) (q : Bytes) :
    s.lookup q = f q := (rep.run q none).1

theorem prior (s : Index β) (k : Bytes) (v : β) :
    (s.install k v).1 = s.lookup k := by
  obtain ⟨_, _, rep⟩ := s.valid
  exact (rep.run k (some v)).1.trans (read rep k).symm

theorem lookup_install (s : Index β) (k : Bytes) (v : β) (q : Bytes) :
    (s.install k v).2.lookup q = if q = k then (s.lookup k).or (some v) else s.lookup q := by
  obtain ⟨_, _, rep⟩ := s.valid
  obtain ⟨_, next⟩ := (rep.run k (some v)).2.1
  rw [read rep k, read rep q]
  exact read (s := (s.install k v).2) next q

/-- Worst-case bounds in terms of the number of stored keys. The same
operation and bounds apply with any number of other live roots. -/
theorem work (s : Index β) (k : Bytes) (req : Option β) :
    let a := s.root.run k req
    let limit := 2 * (s.root.size + 1).log2
    a.comparisons ≤ limit ∧ a.nodes ≤ limit + 1 ∧
      (req = none ∨ s.lookup k ≠ none → a.root = s.root ∧ a.nodes = 0) := by
  obtain ⟨_, h, rep⟩ := s.valid
  have height : h ≤ (s.root.size + 1).log2 := (Nat.le_log2 (by omega)).mpr rep.capacity
  obtain ⟨_, _, ci, cn, keep⟩ := rep.run k req
  rw [read rep k]
  exact ⟨by omega, by omega, keep⟩

private def Grows (old : Tree β) : Change β → Prop
  | .keep _ => True
  | .put t => t.size = old.size + 1
  | .split l _ _ r => l.size + 1 + r.size = old.size + 1

private theorem grows (t : Tree β) : Grows t (t.search k req).change := by
  induction t with
  | empty => cases req <;> simp [Tree.search, Grows, Tree.size]
  | two l a x r il ir =>
    rw [Tree.search]
    cases order k a
    · cases e : (l.search k req).change <;> rw [e] at il <;>
        simp [rise, e, Grows, Tree.size] at il ⊢ <;> omega
    · trivial
    · cases e : (r.search k req).change <;> rw [e] at ir <;>
        simp [rise, e, Grows, Tree.size] at ir ⊢ <;> omega
  | three l a x m b y r il im ir =>
    rw [Tree.search]
    cases order k a
    · cases e : (l.search k req).change <;> rw [e] at il <;>
        simp [rise, e, Grows, Tree.size] at il ⊢ <;> omega
    · trivial
    · cases order k b
      · cases e : (m.search k req).change <;> rw [e] at im <;>
          simp [rise, e, Grows, Tree.size] at im ⊢ <;> omega
      · trivial
      · cases e : (r.search k req).change <;> rw [e] at ir <;>
          simp [rise, e, Grows, Tree.size] at ir ⊢ <;> omega

/-- Size counts first uses, independently of splits or insertion order. -/
theorem size_install (s : Index β) (k : Bytes) (v : β) :
    (s.install k v).2.root.size = s.root.size + (s.lookup k).isNone.toNat := by
  obtain ⟨_, _, rep⟩ := s.valid
  have result := (rep.search (k := k) (req := some v) (by simp [Above]) (by simp [Below])).result
  have g := grows (k := k) (req := some v) s.root
  rw [read rep k]
  simp only [install, Tree.run]
  cases e : (s.root.search k (some v)).change <;> rw [e] at g result
  · have hit := result.2.1
    simp at hit
    obtain ⟨_, he⟩ := Option.ne_none_iff_exists'.mp hit
    simp [he]
  all_goals simp [result.1, Tree.size]; exact g

end Index
end Cylor.ActionIndex
