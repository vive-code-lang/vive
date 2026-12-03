-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Vacant

/-! Replace one physical bucket and account for its occupancy. These
    lemmas keep the abstract count and concrete sparse owner synchronized. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Table
variable {t : Table} {y : Pair}
def put (t : Table) (i : Nat) (x : Option Pair) := Table.mk (t.cells.set! i x)

@[simp] theorem put_width (t : Table) (i x) : (t.put i x).width = t.width := by
  simp [put,width,Array.set!_eq_setIfInBounds]

@[simp] theorem put_ne (h : i ≠ j) : (t.put i x).at? j = t.at? j := by
  simp [put,at?,Array.set!_eq_setIfInBounds,h]

@[simp] theorem put_hit (h : i < t.width) : (t.put i x).at? i = x := by
  simp [put,at?,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt (show i < t.cells.size from h)]

theorem put_buckets (t : Table) (i x) :
    (t.put i x).buckets = t.buckets.set! i (x.map Pair.record) := by
  simp [put,buckets,Array.set!_eq_setIfInBounds]

private def count (v : Option Pair) := if v.isSome then 1 else 0
private theorem count_cons (v : Option Pair) (l : List (Option Pair)) :
    ((v::l).filterMap id).length = (l.filterMap id).length + count v := by
  cases v <;> simp [count]

private theorem count_set (l : List (Option Pair)) (x : Option Pair) (h : i < l.length) :
    ((l.set i x).filterMap id).length + count l[i] = (l.filterMap id).length + count x := by
  induction l generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero =>
      change ((x::xs).filterMap id).length + count a = _
      rw [count_cons,count_cons]
      omega
    | succ i =>
      have le : i < xs.length := by simpa using h
      have eq := ih le
      change ((a::xs.set i x).filterMap id).length + count xs[i] = _
      rw [count_cons,count_cons]
      omega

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

theorem erase_storage (h : t.at? i = some x) :
    (t.put i none).storage = .indexed (t.len-1) (t.buckets.set! i none) := by
  have cnt := erase_len h
  rw [storage,put_buckets,show (t.put i none).len = t.len-1 by omega]; rfl

theorem insert_storage (le : i < t.width) (h : t.at? i = none) :
    (t.put i (some y)).storage = .indexed (t.len+1) (t.buckets.set! i y.record) := by
  rw [storage,put_buckets,insert_len le h]; rfl

theorem replace_storage (h : t.at? i = some x) :
    (t.put i (some y)).storage = .indexed t.len (t.buckets.set! i y.record) := by
  rw [storage,put_buckets,replace_len h]; rfl

end Table

end Vive.Core.Reference.Library.WordMap
