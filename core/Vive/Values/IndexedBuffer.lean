import Std

namespace Vive.Values.IndexedBuffer

/-- Grow the logical capacity with empty cells; the initialized prefix of a
    word owner and occupied sparse slots keep their original contents. -/
def extend (cells : Array α) (n : Nat) (empty : α) : Array α :=
  cells ++ Array.replicate (n - cells.size) empty

theorem extend_old (cells : Array α) (empty : α) (h : i < cells.size) :
    (extend cells n empty)[i]? = cells[i]? := by
  simp [extend, Array.getElem?_append, h]

theorem extend_new (cells : Array α) (empty : α) (lo : cells.size ≤ i) (hi : i < n) :
    (extend cells n empty)[i]? = some empty := by
  simp [extend, Array.getElem?_append, Nat.not_lt_of_le lo, Array.getElem?_replicate, (show i - cells.size < n - cells.size by omega)]

/-- An indexed exchange returns the original element and moves the incoming
    element into that position of the initialized prefix. -/
def exchange (cells : Array α) (i : Nat) (item : α) : Option (Array α × α) :=
  if h : i < cells.size then some (cells.set i item, cells[i]) else none

/-- Counting the caller's slot as well as the buffer preserves each complete
    value, including the identities of any move-only fields. -/
theorem exchange_perm {cells : Array α} {i : Nat} {item old : α} {updated : Array α}
    (step : exchange cells i item = some (updated, old)) :
    (old :: updated.toList).Perm (item :: cells.toList) := by
  unfold exchange at step
  split at step
  next h =>
    cases step
    simpa using List.set_set_perm (as := item :: cells.toList) (i := 0) (j := i+1)
      (by simp) (by simpa using h)
  next => contradiction

/-- Both indices must lie in the initialized prefix before either cell moves. -/
def swap (cells : Array α) (i j : Nat) : Option (Array α) :=
  if hi : i < cells.size then
    if hj : j < cells.size then some (cells.swap i j) else none
  else none

theorem swap_perm {cells updated : Array α} (step : swap cells i j = some updated) :
    updated.Perm cells := by
  unfold swap at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  cases step
  apply Array.swap_perm

/-- Insert only into allocated room at a boundary of the live prefix. -/
def insert (cells : Array α) (cap i : Nat) (item : α) : Option (Array α) :=
  if i ≤ cells.size ∧ cells.size < cap then
    some ((cells.toList.take i ++ item :: cells.toList.drop i).toArray)
  else none

theorem insert_perm {cells updated : Array α} {cap i : Nat} {item : α}
    (step : insert cells cap i item = some updated) :
    updated.toList.Perm (item :: cells.toList) := by
  unfold insert at step
  split at step
  next =>
    cases step
    simpa using (List.perm_middle (a := item) (l₁ := cells.toList.take i) (l₂ := cells.toList.drop i))
  next => contradiction

/-- Return the original element while preserving the order of the rest. -/
def remove (cells : Array α) (i : Nat) : Option (Array α × α) :=
  if h : i < cells.size then
    some ((cells.toList.eraseIdx i).toArray, cells[i])
  else none

theorem remove_perm {cells updated : Array α} {i : Nat} {old : α}
    (step : remove cells i = some (updated, old)) :
    (old :: updated.toList).Perm cells.toList := by
  unfold remove at step
  split at step
  next h =>
    cases step
    have hi : i < cells.toList.length := by simpa using h
    have original := List.take_append_drop i cells.toList
    rw [List.drop_eq_getElem_cons hi] at original
    have transfer := (List.perm_middle (a := cells.toList[i]) (l₁ := cells.toList.take i)
      (l₂ := cells.toList.drop (i + 1))).symm
    rw [original] at transfer
    simpa [List.eraseIdx_eq_take_drop_succ] using transfer
  next => contradiction

end Vive.Values.IndexedBuffer
