import Std

namespace Vive.Values.IndexedBuffer

/-- Look only at the next `count` positions. -/
private def scan (used : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if used start then some start else scan used (start+1) n

private theorem scan_some {used : Nat → Bool} {start count found : Nat}
    (h : scan used start count = some found) :
    start ≤ found ∧ found < start+count ∧ used found = true ∧
      ∀ j, start ≤ j → j < found → used j = false := by
  induction count generalizing start with
  | zero => simp [scan] at h
  | succ count ih =>
    cases first : used start with
    | true =>
      simp [scan, first] at h
      subst found
      exact ⟨by omega, by omega, first, fun j lo hi => by omega⟩
    | false =>
      simp [scan, first] at h
      obtain ⟨lo, hi, yes, gap⟩ := ih h
      refine ⟨by omega, by omega, yes, ?_⟩
      intro j left right
      by_cases atStart : j = start
      · simpa [atStart] using first
      · exact gap j (by omega) right

private theorem scan_none {used : Nat → Bool} {start count : Nat}
    (h : scan used start count = none) :
    ∀ j, start ≤ j → j < start+count → used j = false := by
  induction count generalizing start with
  | zero => intros; omega
  | succ count ih =>
    cases first : used start with
    | true => simp [scan, first] at h
    | false =>
      simp [scan, first] at h
      intro j lo hi
      by_cases atStart : j = start
      · simpa [atStart] using first
      · exact ih h j (by omega) (by omega)

/-- Return the first occupied slot in [start, limit), or limit if none exists. -/
def findOccupied (cells : Array (Option α)) (start limit : Nat) : Nat :=
  (scan (fun i => cells[i]?.join.isSome) start (min limit cells.size - start)).getD limit

theorem findOccupied_spec (cells : Array (Option α)) (start limit : Nat) :
    let i := findOccupied cells start limit
    (i = limit ∨ (start ≤ i ∧ i < min limit cells.size ∧ cells[i]?.join.isSome)) ∧
    ∀ j, start ≤ j → j < min i cells.size → cells[j]?.join.isSome = false := by
  unfold findOccupied
  cases found : scan (fun k => cells[k]?.join.isSome) start (min limit cells.size - start) with
  | none =>
    simp only [Option.getD_none]
    exact ⟨Or.inl (by trivial), fun j lo hi => scan_none found j lo (by omega)⟩
  | some i =>
    simp only [Option.getD_some]
    obtain ⟨lo,hi,used,gap⟩ := scan_some found
    exact ⟨Or.inr ⟨lo,by omega,used⟩, fun j left right => gap j left (by omega)⟩

/-- A word of occupancy bits, padded with zeros beyond the end of the storage. -/
def occupiedMask (cells : Array (Option α)) (start : Nat) : UInt64 :=
  let flags := List.ofFn (fun i : Fin 64 => cells[start + i.val]?.join.isSome)
  UInt64.ofBitVec ((BitVec.ofBoolListLE flags).cast (by simp [flags]))

theorem occupiedMask_bit (cells : Array (Option α)) (start : Nat) (i : Fin 64) :
    (occupiedMask cells start).toBitVec.getLsbD i.val = cells[start + i.val]?.join.isSome := by
  simp only [occupiedMask, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_cast,
    BitVec.getLsb_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt,
    Option.getD_some]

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

/-- Reverse a bounded interval of complete residents. Both exterior lists
    come from the original buffer, and no disposer is needed. -/
def reverseRange (cells : Array α) (first count : Nat) : Option (Array α) :=
  if first + count ≤ cells.size then
    let tail := cells.toList.drop first
    some ((cells.toList.take first ++ (tail.take count).reverse ++ tail.drop count).toArray)
  else none

theorem reverseRange_perm {cells updated : Array α} {first count : Nat}
    (step : reverseRange cells first count = some updated) : updated.toList.Perm cells.toList := by
  unfold reverseRange at step
  split at step
  · cases step
    let tail := cells.toList.drop first
    have perm := ((List.reverse_perm (tail.take count)).append_left
      (cells.toList.take first)).append_right (tail.drop count)
    simpa [tail, List.append_assoc, -List.drop_drop] using perm
  · contradiction

/-- Exchange adjacent occupied runs without changing either run's internal order. -/
def rotateOccupied (cells : Array (Option α)) (first cut stop : Nat) : Option (Array (Option α)) :=
  let tail := cells.toList.drop first
  let region := tail.take (stop-first)
  if first ≤ cut ∧ cut ≤ stop ∧ stop ≤ cells.size ∧ region.all Option.isSome then
    let k := cut-first
    some ((cells.toList.take first ++ (region.drop k ++ region.take k) ++ tail.drop (stop-first)).toArray)
  else none

theorem rotateOccupied_perm {cells moved : Array (Option α)} {first cut stop : Nat}
    (ok : rotateOccupied cells first cut stop = some moved) : moved.toList.Perm cells.toList := by
  dsimp only [rotateOccupied] at ok
  split at ok
  · cases ok
    let tail := cells.toList.drop first
    let region := tail.take (stop-first)
    have swapped := ((List.perm_append_comm (l₁ := region.drop (cut-first)) (l₂ := region.take (cut-first))).append_left
      (cells.toList.take first)).append_right (tail.drop (stop-first))
    simpa [region, tail, List.append_assoc, -List.drop_drop] using swapped
  · contradiction

/-- The source slice is read from the original array in either overlap direction. -/
def copyWithin (live : Array α) (first stop dest : Nat) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ dest ≤ live.size ∧ stop-first ≤ live.size-dest then
    some (live.extract 0 dest ++ live.extract first stop ++ live.extract (dest+(stop-first)) live.size)
  else none

private def admitsMove (cells : Array (Option α)) (first stop dest : Nat) : Bool :=
  let count := stop - first
  if first ≤ stop ∧ stop ≤ cells.size ∧ dest ≤ cells.size ∧ count ≤ cells.size - dest then
    (List.range count).all fun i =>
      cells[first + i]!.isSome &&
        (decide (first ≤ dest + i ∧ dest + i < stop) || cells[dest + i]!.isNone)
  else false

/-- Move an occupied run into its new position in the same sparse backing.
    Overlap reuses the original values; only newly covered slots must be vacant. -/
def moveWithin (cells : Array (Option α)) (first stop dest : Nat) : Option (Array (Option α)) :=
  if admitsMove cells first stop dest then
    let positions := List.range (stop - first)
    let order := if first < dest then positions.reverse else positions
    some (order.foldl (fun live i => live.swapIfInBounds (first + i) (dest + i)) cells)
  else none

/-- A live source and vacant newly covered cells guarantee the transfer succeeds. -/
theorem moveWithin_admitted {cells : Array (Option α)} {first stop dest : Nat}
    (bounds : first ≤ stop ∧ stop ≤ cells.size ∧ dest ≤ cells.size ∧ stop - first ≤ cells.size - dest)
    (source : ∀ i, i < stop - first → cells[first + i]!.isSome = true)
    (space : ∀ i, i < stop - first →
      (first ≤ dest + i ∧ dest + i < stop) ∨ cells[dest + i]!.isNone = true) :
    (moveWithin cells first stop dest).isSome = true := by
  have admitted : admitsMove cells first stop dest = true := by
    simp only [admitsMove, if_pos bounds, List.all_eq_true]
    intro i inRange
    have within := List.mem_range.mp inRange
    rcases space i within with overlap | vacant
    · simp [source i within, overlap]
    · simp [source i within, vacant]
  simp [moveWithin, admitted]

private theorem moveRun_perm (order : List Nat) (first dest : Nat) (cells : Array α) :
    (order.foldl (fun live i => live.swapIfInBounds (first + i) (dest + i)) cells).Perm cells := by
  induction order generalizing cells with
  | nil => exact Array.Perm.refl _
  | cons offset rest ih =>
    apply (ih (cells.swapIfInBounds (first + offset) (dest + offset))).trans
    unfold Array.swapIfInBounds
    split
    · split
      · apply Array.swap_perm
      · exact Array.Perm.refl _
    · exact Array.Perm.refl _

/-- Includes vacancies and opaque residents. No original occurrence can be
    created or destroyed by a successful range transfer. -/
theorem moveWithin_perm {cells moved : Array (Option α)} {first stop dest : Nat}
    (ok : moveWithin cells first stop dest = some moved) : moved.Perm cells := by
  by_cases valid : admitsMove cells first stop dest = true
  · simp only [moveWithin, if_pos valid, Option.some.injEq] at ok
    subst moved
    apply moveRun_perm
  · simp [moveWithin, valid] at ok


/-- Copy the original scalar range when the complete tail fits. -/
def extendWithin (live : Array α) (cap first stop : Nat) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ live.size + (stop-first) ≤ cap then
    some (live ++ live.extract first stop)
  else none

/-- Replace precisely the initialized interval, or leave the buffer untouched. -/
def copyFromSlice (live : Array α) (first stop : Nat) (source : Subarray α) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ stop - first = source.size then
    some (live.extract 0 first ++ source.toArray ++ live.extract stop live.size)
  else none

/-- Append the complete immutable scalar view if it fits the destination's backing. -/
def appendSlice (live : Array α) (capacity : Nat) (source : Subarray α) : Option (Array α) :=
  if live.size + source.size ≤ capacity then some (live ++ source.toArray) else none

end Vive.Values.IndexedBuffer
