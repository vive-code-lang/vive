-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Vacant
import Vive.Core.Reference.Library.Sparse.Occupancy

/-! Replace one physical bucket and account for its occupancy. These
    lemmas keep the abstract count and concrete sparse owner synchronized. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t : Table K} {y : Pair K} {read : Pair K → Value}
def put (t : Table K) (i : Nat) (x : Option (Pair K)) := Table.mk (t.cells.set! i x)

@[simp] theorem put_width (t : Table K) (i x) : (t.put i x).width = t.width := by
  simp [put,width,Array.set!_eq_setIfInBounds]

@[simp] theorem put_ne (h : i ≠ j) : (t.put i x).at? j = t.at? j := by
  simp [put,at?,Array.set!_eq_setIfInBounds,h]

@[simp] theorem put_hit (h : i < t.width) : (t.put i x).at? i = x := by
  simp [put,at?,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt (show i < t.cells.size from h)]

theorem put_buckets [KeyForm K] (t : Table K) (i x) :
    (t.put i x).buckets read = (t.buckets read).set! i (x.map (·.record read)) := by
  simp [put,buckets,Array.set!_eq_setIfInBounds]

open Sparse.Occupancy (count count_set)

private theorem put_len (h : i < t.width) :
    (t.put i x).len + count (t.at? i) = t.len + count x := by
  have lt : i < t.cells.size := h
  have eq := count_set t.cells.toList x (show i < t.cells.toList.length by simpa using lt)
  simpa [len,entries,put,at?,getElem?_pos t.cells i lt,Array.set!_eq_setIfInBounds] using eq

theorem replace_len (h : t.at? i = some x) : (t.put i (some y)).len = t.len := by
  simpa [h,count] using put_len (x := some y) (inside h)

theorem insert_len (le : i < t.width) (h : t.at? i = none) : (t.put i (some y)).len = t.len + 1 := by
  simpa [h,count] using put_len (x := some y) le

theorem erase_len (h : t.at? i = some x) : (t.put i none).len + 1 = t.len := by
  simpa [h,count] using put_len (x := none) (inside h)

theorem erase_storage [KeyForm K] (h : t.at? i = some x) :
    (t.put i none).storage read = .indexed (t.len-1) ((t.buckets read).set! i none) := by
  have cnt := erase_len h
  rw [storage,put_buckets,show (t.put i none).len = t.len-1 by omega]; rfl

theorem insert_storage [KeyForm K] (le : i < t.width) (h : t.at? i = none) :
    (t.put i (some y)).storage read = .indexed (t.len+1) ((t.buckets read).set! i (y.record read)) := by
  rw [storage,put_buckets,insert_len le h]; rfl

theorem replace_storage [KeyForm K] (h : t.at? i = some x) :
    (t.put i (some y)).storage read = .indexed t.len ((t.buckets read).set! i (y.record read)) := by
  rw [storage,put_buckets,replace_len h]; rfl

end Table

end Vive.Core.Reference.Library.WordMap
