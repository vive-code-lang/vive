import Vive.Values.IndexedBuffer

/-! Ordered removal in `std/owned_vector.vive` takes the tail, then exchanges
    it through the suffix in descending index order. These are the same array
    operations used by the Values interpreter for `buffer.take` and
    `buffer.exchange`. Indices here are natural numbers. The element type is
    unrestricted, so the result also applies to values with resource fields. -/
namespace Vive.Values.IndexedBuffer.VectorRemove

/-- Visit the highest remaining index first. A refused exchange yields none,
    so a successful result also proves every intermediate index was valid. -/
private def shift (start : Nat) : Nat → Array α → α → Option (Array α × α)
  | 0, cells, item => some (cells, item)
  | n + 1, cells, item => do
    let (updated, resident) ← exchange cells (start + n) item
    shift start n updated resident

/-- The source checks the index before taking the last resident. -/
def removeByExchange (cells : Array α) (index : Nat) : Option (Array α × α) := do
  if index < cells.size then
    let tail ← cells.back?
    shift index (cells.size - 1 - index) cells.pop tail
  else none

private theorem exchange_focus (pre post : List α) (old new : α) :
    exchange (pre ++ old :: post).toArray pre.length new =
      some ((pre ++ new :: post).toArray, old) := by
  have valid : pre.length < (pre ++ old :: post).toArray.size := by simp
  simp [exchange, valid, List.set_toArray, List.set_append_right, List.getElem_append_right]

private theorem shift_window (pre : List α) (first : α) (rev : List α) (post : List α) (item : α) :
    shift pre.length (rev.length + 1) (pre ++ first :: (rev.reverse ++ post)).toArray item =
      some ((pre ++ (rev.reverse ++ item :: post)).toArray, first) := by
  induction rev generalizing post item with
  | nil => simp [shift, exchange_focus]
  | cons last rev ih =>
    have step := exchange_focus (pre ++ first :: rev.reverse) post last item
    have pos : pre.length + (rev.length + 1) = (pre ++ first :: rev.reverse).length := by simp
    simp only [List.length_cons, List.reverse_cons, shift]
    rw [pos]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at step ⊢
    rw [step]
    simpa [List.append_assoc] using ih (item :: post) last

/-- For any prefix and suffix, the caller receives the selected value and the
    vector contains exactly the original survivors in their original order. -/
theorem remove_focus (pre : List α) (target : α) (post : List α) :
    removeByExchange (pre ++ target :: post).toArray pre.length =
      some ((pre ++ post).toArray, target) := by
  cases h : post.reverse with
  | nil =>
    have hp : post = [] := by simpa using congrArg List.reverse h
    subst post
    rw [← List.push_toArray]
    simp only [removeByExchange, Array.size_push, List.size_toArray, Nat.lt_succ_self, ↓reduceIte,
      Array.back?_push, Array.pop_push, Nat.add_sub_cancel, Nat.sub_self, shift]
    simp
  | cons last rev =>
    have hp : post = rev.reverse ++ [last] := by simpa using congrArg List.reverse h
    subst post
    have asPush : (pre ++ target :: (rev.reverse ++ [last])).toArray =
        (pre ++ target :: rev.reverse).toArray.push last := by simp [List.append_assoc]
    rw [asPush]
    have valid : pre.length < (pre ++ target :: rev.reverse).toArray.size + 1 := by simp; omega
    have count : (pre ++ target :: rev.reverse).toArray.size + 1 - 1 - pre.length =
        rev.length + 1 := by simp; omega
    simp only [removeByExchange, Array.size_push, valid, ↓reduceIte, Array.pop_push,
      Array.back?_push, count, Option.bind_some, bind, Option.bind]
    simpa [List.append_assoc] using shift_window pre target rev [] last

/-- This loop implements the existing ordered-removal specification, including
    refusal before mutation at an out-of-range index. -/
theorem remove_eq_spec (cells : Array α) (index : Nat) :
    removeByExchange cells index = remove cells index := by
  by_cases h : index < cells.size
  · have hi : index < cells.toList.length := by simpa using h
    have parts := List.take_append_drop index cells.toList
    rw [List.drop_eq_getElem_cons hi] at parts
    have preLen : (cells.toList.take index).length = index := by
      simp [Nat.min_eq_left (Nat.le_of_lt hi)]
    have result := remove_focus (cells.toList.take index) cells.toList[index]
      (cells.toList.drop (index + 1))
    rw [parts, preLen] at result
    simpa [remove, h, List.eraseIdx_eq_take_drop_succ] using result
  · simp [removeByExchange, remove, h]

end Vive.Values.IndexedBuffer.VectorRemove
