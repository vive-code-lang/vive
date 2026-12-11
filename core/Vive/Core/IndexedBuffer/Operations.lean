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
def exchange (cells : Array α) (i : Nat) (item : α) : Option (Array α × α) :=
  if h : i < cells.size then some (cells.set i item, cells[i]) else none

/-- Both indices must lie in the initialized prefix before either cell moves. -/
def swap (cells : Array α) (i j : Nat) : Option (Array α) :=
  if hi : i < cells.size then
    if hj : j < cells.size then some (cells.swap i j) else none
  else none

/-- Insert only into allocated room at a boundary of the live prefix. -/
def insert (cells : Array α) (cap i : Nat) (item : α) : Option (Array α) :=
  if i ≤ cells.size ∧ cells.size < cap then
    some ((cells.toList.take i ++ item :: cells.toList.drop i).toArray)
  else none

/-- Return the original element while preserving the order of the rest. -/
def remove (cells : Array α) (i : Nat) : Option (Array α × α) :=
  if h : i < cells.size then
    some ((cells.toList.eraseIdx i).toArray, cells[i])
  else none

/-- Reverse a bounded interval of complete residents. Both exterior lists
    come from the original buffer, and no disposer is needed. -/
def reverseRange (cells : Array α) (first count : Nat) : Option (Array α) :=
  if first + count ≤ cells.size then
    let tail := cells.toList.drop first
    some ((cells.toList.take first ++ (tail.take count).reverse ++ tail.drop count).toArray)
  else none

/-- Exchange adjacent occupied runs without changing either run's internal order. -/
def rotateOccupied (cells : Array (Option α)) (first cut stop : Nat) : Option (Array (Option α)) :=
  let tail := cells.toList.drop first
  let region := tail.take (stop-first)
  if first ≤ cut ∧ cut ≤ stop ∧ stop ≤ cells.size ∧ region.all Option.isSome then
    let k := cut-first
    some ((cells.toList.take first ++ (region.drop k ++ region.take k) ++ tail.drop (stop-first)).toArray)
  else none

/-- The source slice is read from the original array in either overlap direction. -/
def copyWithin (live : Array α) (first stop dest : Nat) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ dest ≤ live.size ∧ stop-first ≤ live.size-dest then
    some (live.extract 0 dest ++ live.extract first stop ++ live.extract (dest+(stop-first)) live.size)
  else none

/-- The source must be occupied. Only new target positions need vacancies. -/
def admitsMove (cells : Array (Option α)) (first stop dest : Nat) : Bool :=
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

/-- Copy the original scalar range when the complete tail fits. -/
def extendWithin (live : Array α) (cap first stop : Nat) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ live.size + (stop-first) ≤ cap then
    some (live ++ live.extract first stop)
  else none

/-- Materialize the bounded interval so each copied resident has a source index. -/
def materialize (source : Subarray α) : Array α :=
  source.array.extract source.start source.stop

/-- Replace precisely the initialized interval, or leave the buffer untouched. -/
def copyFromSlice (live : Array α) (first stop : Nat) (source : Subarray α) : Option (Array α) :=
  if first ≤ stop ∧ stop ≤ live.size ∧ stop - first = source.size then
    some (live.extract 0 first ++ materialize source ++ live.extract stop live.size)
  else none

/-- Append the complete immutable scalar view if it fits the destination's backing. -/
def appendSlice (live : Array α) (capacity : Nat) (source : Subarray α) : Option (Array α) :=
  if live.size + source.size ≤ capacity then some (live ++ materialize source) else none

end Vive.Core.IndexedBuffer
