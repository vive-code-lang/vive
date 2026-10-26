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

end Vive.Values.IndexedBuffer
