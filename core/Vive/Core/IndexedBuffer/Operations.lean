-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask.Pack

/-! Reference operations on dense and sparse resident arrays. Their search,
    growth and permutation proofs are in Vive.Core.IndexedBuffer. -/
namespace Vive.Core.IndexedBuffer

/-- Search an index interval from either end without materializing the positions. -/
@[specialize] def findIndex? (used : Nat → Bool) (reverse : Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    let i := if reverse then start+n else start
    if used i then some i else findIndex? used reverse (if reverse then start else start+1) n

/-- Return the first occupied slot in [start, limit), or limit if none exists. -/
def findOccupied (cells : Array (Option α)) (start limit : Nat) : Nat :=
  (findIndex? (fun i => cells[i]?.join.isSome) false start (min limit cells.size - start)).getD limit

/-- A word of occupancy bits, padded with zeros beyond the end of the storage. -/
def occupiedMask (cells : Array (Option α)) (start : Nat) : UInt64 :=
  BitMask.wordOf cells Option.isSome start

/-- Grow the logical capacity with empty cells; the initialized prefix of a
    word owner and occupied sparse slots keep their original contents. -/
def extend (cells : Array α) (n : Nat) (empty : α) : Array α :=
  cells ++ Array.replicate (n - cells.size) empty

/-- An indexed exchange returns the original element and moves the incoming
    element into that position of the initialized prefix. -/
@[inline] def exchange (cells : Array α) (i : Nat) (item : α) : Option (Array α × α) :=
  if h : i < cells.size then
    let old := cells[i]
    some (cells.set i item, old)
  else none

/-- Both indices must lie in the initialized prefix before either cell moves. -/
@[inline] def swap (cells : Array α) (i j : Nat) : Option (Array α) :=
  if hi : i < cells.size then
    if hj : j < cells.size then some (cells.swap i j) else none
  else none

/-- Insert only into allocated room at a boundary of the live prefix. -/
def insert (cells : Array α) (cap i : Nat) (item : α) : Option (Array α) :=
  if h : i ≤ cells.size ∧ cells.size < cap then some (cells.insertIdx i item h.1) else none

/-- Return the original element while preserving the order of the rest. -/
def remove (cells : Array α) (i : Nat) : Option (Array α × α) :=
  if h : i < cells.size then
    let item := cells[i]
    some (cells.eraseIdx i, item)
  else none

/-- Replace the half-open interval, retaining both exterior runs. -/
abbrev splice (cells : Array α) (first stop : Nat) (items : Array α) :=
  cells.take first ++ items ++ cells.drop stop

@[inline] private def putCell (s : Nat × Array α) (item : α) :=
  (s.1+1, s.2.setIfInBounds s.1 item)

private theorem putCells (pre rest items : List α) (fit : items.length ≤ rest.length) :
    (items.foldl putCell (pre.length,(pre ++ rest).toArray)).2 =
      (pre ++ items ++ rest.drop items.length).toArray := by
  induction items generalizing rest pre with
  | nil => simp
  | cons x xs ih =>
    cases rest with
    | nil => contradiction
    | cons y ys =>
      simpa [putCell,Array.setIfInBounds,List.append_assoc] using ih (pre ++ [x]) ys (by simpa using fit)

/-- Equal-length replacements can reuse the exterior of the original array. -/
private def updateRun (cells : Array α) (first stop : Nat) (items : Array α) : Array α :=
  if first = 0 ∧ stop = cells.size then items
  else if first + items.size = stop ∧ stop ≤ cells.size then
    (items.foldl putCell (first,cells)).2
  else splice cells first stop items

@[csimp] private theorem splice_eq_updateRun : @splice = @updateRun := by
  funext α cells first stop items
  unfold updateRun
  split
  · rename_i whole
    obtain ⟨rfl,rfl⟩ := whole
    simp [splice,Array.take,Array.drop]
  split <;> rename_i h
  · obtain ⟨rfl,bound⟩ := h
    have put := putCells (cells.toList.take first) (cells.toList.drop first) items.toList (by simp; omega)
    rw [←Array.foldl_toList]
    apply Array.toList_inj.mp
    simpa [splice, Array.take, Array.drop, List.extract, List.take_of_length_le,
      Nat.min_eq_left (show first ≤ cells.size by omega)] using congrArg Array.toList put.symm
  · rfl

/-- Reverse a bounded interval of complete residents. -/
@[inline] def reverseRange (cells : Array α) (first count : Nat) : Option (Array α) :=
  let stop := first + count
  if stop ≤ cells.size then some (splice cells first stop (cells.extract first stop).reverse)
  else none

/-- Exchange adjacent occupied runs without changing either run's internal order. -/
@[inline] def rotateOccupied (cells : Array (Option α)) (first cut stop : Nat) : Option (Array (Option α)) :=
  if first ≤ cut ∧ cut ≤ stop ∧ stop ≤ cells.size ∧ cells.all Option.isSome first stop then
    some (splice cells first stop (cells.extract cut stop ++ cells.extract first cut))
  else none

/-- The source slice is read from the original array in either overlap direction. -/
@[inline] def copyWithin (live : Array α) (first stop dest : Nat) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ dest ≤ live.size ∧ stop-first ≤ live.size-dest then
    some (splice live dest (dest + (stop - first)) (live.extract first stop))
  else none

/-- The source is occupied. Any part of the target outside it is vacant. -/
def admitsMove (cells : Array (Option α)) (first stop dest : Nat) : Bool :=
  let count := stop - first
  if first ≤ stop ∧ stop ≤ cells.size ∧ dest ≤ cells.size ∧ count ≤ cells.size - dest then
    cells.all Option.isSome first stop &&
      if dest < first then cells.all Option.isNone dest (min first (dest + count))
      else cells.all Option.isNone (max dest stop) (dest + count)
  else false

/-- Exchange from the far end when the target starts above the source. -/
def Move.walk (back : Bool) (first dest count : Nat) (cells : Array α) : Array α :=
  match count with
  | 0 => cells
  | n+1 =>
    if back then Move.walk back first dest n (cells.swapIfInBounds (first+n) (dest+n))
    else Move.walk back (first+1) (dest+1) n (cells.swapIfInBounds first dest)

/-- Move an occupied run into its new position in the same sparse backing.
    Overlap reuses the original values; only newly covered slots must be vacant. -/
@[inline] def moveWithin (cells : Array (Option α)) (first stop dest : Nat) : Option (Array (Option α)) :=
  if admitsMove cells first stop dest then
    some (Move.walk (first < dest) first dest (stop - first) cells)
  else none

/-- Copy the original scalar range when the complete tail fits. -/
@[inline] def extendWithin (live : Array α) (cap first stop : Nat) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ live.size + (stop-first) ≤ cap then
    some (live ++ live.extract first stop)
  else none

/-- Materialize the bounded interval so each copied resident has a source index. -/
def materialize (source : Subarray α) : Array α :=
  source.array.extract source.start source.stop

theorem size_materialize (src : Subarray α) : (materialize src).size = src.size := by
  simp [materialize,Subarray.size,Nat.min_eq_left src.stop_le_array_size]

private theorem foldSlice (src : Subarray α) (f : β → α → β) (init : β) :
    (materialize src).foldl f init = src.foldl f init :=
  (Array.foldlM_start_stop (m := Id)).symm

/-- A complete immutable view can share its backing. -/
private def snapshot (src : Subarray α) :=
  if src.start = 0 ∧ src.stop = src.array.size then src.array else materialize src

@[csimp] private theorem materialize_eq_snapshot : @materialize = @snapshot := by
  funext α src
  unfold snapshot
  split <;> simp_all [materialize]

/-- Compare from the end, as Array.isEqv does. -/
@[inline] def equalElements (n m : Nat) (eqAt : (i : Nat) → i < n → i < m → Bool) : Bool :=
  if h : n = m then go h n (Nat.le_refl _) else false
where
  @[specialize] go (h : n = m) : (k : Nat) → k ≤ n → Bool
    | 0, _ => true
    | k+1, hk => eqAt k hk (h ▸ hk) && go h k (by omega)

@[inline] def equalSlices (x y : Subarray α) (eqv : α → α → Bool) : Bool :=
  equalElements x.size y.size fun i hi hj => eqv x[i] y[i]

@[inline] def equalBytes (x y : ByteArray) : Bool :=
  equalElements x.size y.size fun i hi hj => x[i] == y[i]

/-- Copy one live seed over a fitted interval. A missing first index
    means initialize only the vacant suffix, never shorten a longer buffer. -/
def fillRange (live : Array α) (cap : Nat) (first : Option Nat) (stop : Nat) (seed : α) :
    Option (Array α) :=
  let start := first.getD (min live.size stop)
  if start ≤ live.size ∧ start ≤ stop ∧ stop ≤ cap then
    some (splice live start stop (Array.replicate (stop-start) seed))
  else none

/-- Replace precisely the initialized interval, or leave the buffer untouched. -/
@[inline] def copyFromSlice (live : Array α) (first stop : Nat) (source : Subarray α) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ stop - first = source.size then
    some (splice live first stop (materialize source))
  else none

/-- Read a partial copy directly into the destination. -/
@[inline] private def copySlice (live : Array α) (first stop : Nat) (src : Subarray α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ stop - first = src.size then
    if first = 0 ∧ stop = live.size then some (materialize src)
    else some (src.foldl putCell (first,live)).2
  else none

@[csimp] private theorem copyFromSlice_eq_direct : @copyFromSlice = @copySlice := by
  funext α live first stop src
  unfold copyFromSlice copySlice
  split
  · rename_i fit
    rw [splice_eq_updateRun]
    simp only [updateRun,size_materialize,if_pos (show first + src.size = stop ∧ stop ≤ live.size by omega),← foldSlice]
    split <;> rfl
  · rfl

@[simp] private abbrev appendFrom (live : Array α) (src : Subarray α) := live ++ materialize src

@[inline] private def appendView (live : Array α) (src : Subarray α) :=
  if live.size = 0 then materialize src else src.foldl Array.push live

@[csimp] private theorem appendFrom_eq_view : @appendFrom = @appendView := by
  funext α live src
  unfold appendView
  split
  · rename_i h
    simp [appendFrom,Array.eq_empty_of_size_eq_zero h]
  · exact foldSlice src Array.push live

/-- Append the complete immutable scalar view if it fits the destination's backing. -/
@[inline] def appendSlice (live : Array α) (capacity : Nat) (source : Subarray α) : Option (Array α) :=
  if live.size + source.size ≤ capacity then some (appendFrom live source) else none

end Vive.Core.IndexedBuffer
