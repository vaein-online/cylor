/- The WOTS+ elements and the XMSS authentication path both travel as a
concatenation of 64-byte digests. Prove the actual indexed reader inverts it. -/
import Cylor.Wots

namespace Cylor.Crypto

open Wire

theorem digest_roundtrip (x : Digest64) : digest? (toArray (ofArray x.val)) = some x := by
  rw [bytes_roundtrip, digest?, dif_pos x.property]

private theorem slice (xs : List Digest64) (j : Nat) (h : j < xs.length) :
    let bytes := toArray (xs.flatMap fun x => ofArray x.val)
    bytes.extract (64 * j) (64 * (j + 1)) = xs[j].val := by
  have extract (ys : Bytes) :
      ofArray ((toArray ys).extract (64 * j) (64 * (j+1))) =
        (ys.drop (64 * j)).take 64 := by
    rw [← array_roundtrip ys] -- expose the byte list on the right
    rw [bytes_roundtrip]
    simp [ofArray, ByteArray.extract, ByteArray.copySlice, ByteArray.empty, ByteArray.mkEmpty,
      Nat.mul_succ, Nat.add_sub_cancel_left]
  have inj {a b : ByteArray} (eq : ofArray a = ofArray b) : a = b := by
    simpa only [bytes_roundtrip] using congrArg toArray eq
  apply inj
  rw [extract]
  clear extract
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    have len : (ofArray x.val).length = 64 := by
      simpa [ofArray, ByteArray.size] using x.property
    rw [List.flatMap_cons]
    cases j with
    | zero => simp only [Nat.mul_zero, List.drop_zero, ← len, List.take_left, List.getElem_cons_zero]
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm,
        show 64 + 64*j = (ofArray x.val).length + 64*j by rw [len],
        List.drop_append, List.getElem_cons_succ]
      exact ih j (by simpa using h)

/-- Return the original digests in wire order, for any number of fields. -/
theorem digests_roundtrip {n : Nat} (xs : List Digest64) (len : xs.length = n) :
    let bytes := toArray (xs.flatMap fun x => ofArray x.val)
    ∃ v : Vector Digest64 n,
      digests (fun j : Fin n => digest? (bytes.extract (64*j.val) (64*(j.val+1)))) = some v ∧
      v.toArray.toList = xs := by
  intro bytes
  let read (j : Fin n) := digest? (bytes.extract (64*j.val) (64*(j.val+1)))
  have atIndex (j : Nat) (h : j < n) : read ⟨j, h⟩ = some (xs[j]'(by omega)) := by
    unfold read bytes
    rw [slice xs j (by omega), digest?, dif_pos (xs[j]'(by omega)).property]
  have readFirst (k : Nat) (hk : k ≤ n) :
      ∃ v, digests.go read k hk = some v ∧ v.toArray.toList = xs.take k := by
    induction k with
    | zero => exact ⟨_, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨v, ok, eq⟩ := ih (Nat.le_of_succ_le hk)
      rw [digests.go, ok]
      refine ⟨v.push (xs[k]'(by omega)), ?_, ?_⟩
      · simp [atIndex k hk]
      · simp only [Vector.push, Array.push_toList, eq, List.take_succ,
          List.getElem?_eq_getElem (show k < xs.length by omega), Option.toList]
  obtain ⟨v, ok, eq⟩ := readFirst n (Nat.le_refl _)
  exact ⟨v, ok, eq.trans (by rw [← len, List.take_length])⟩

private theorem wots_bytes (xs : Wots.Elements) :
    Wots.toBytes xs = toArray (xs.toArray.toList.flatMap fun x => ofArray x.val) := by
  have append (a b : ByteArray) : ofArray (a ++ b) = ofArray a ++ ofArray b := by
    change ofArray (ByteArray.append a b) = _
    simp [ofArray, ByteArray.append, ByteArray.copySlice, ByteArray.size]
  have fold (ds : List Digest64) (acc : ByteArray) :
      ofArray (ds.foldl (fun out x => out ++ x.val) acc) =
        ofArray acc ++ ds.flatMap fun x => ofArray x.val := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih => rw [List.foldl_cons, ih, append, List.flatMap_cons, List.append_assoc]
  rw [← bytes_roundtrip (Wots.toBytes xs), Wots.toBytes, ← Array.foldl_toList, fold]
  rfl

theorem Wots.fromBytes_toBytes (xs : Wots.Elements) :
    Wots.fromBytes? (Wots.toBytes xs) = some xs := by
  obtain ⟨v, read, eq⟩ := digests_roundtrip (n := 131) xs.toArray.toList (by simp)
  have same : v = xs := Vector.toArray_inj (by simpa using congrArg List.toArray eq)
  subst v
  simp only [Wots.fromBytes?, Wots.toBytes_size, beq_self_eq_true, guard, if_true,
    Option.bind_eq_bind, Option.some_bind, Option.pure_def, Wots.elements]
  rw [wots_bytes]
  exact read

end Cylor.Crypto
