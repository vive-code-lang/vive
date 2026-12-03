-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Updating a sparse slot changes its total occupancy by the
    difference between the incoming and displaced counts. -/
namespace Vive.Core.Reference.Library.Sparse.Occupancy

def count (v : Option α) := if v.isSome then 1 else 0
private theorem count_cons (v : Option α) (l : List (Option α)) :
    ((v::l).filterMap id).length = (l.filterMap id).length + count v := by
  cases v <;> simp [count]

theorem count_set (l : List (Option α)) (x : Option α) (h : i < l.length) :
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

def total (xs : Array (Option α)) := (xs.toList.filterMap id).length
theorem update {i : Nat} (xs : Array (Option α)) (h : xs[i]?=some old) (v : Option α) :
    total (xs.set! i v)+count old=total xs+count v := by
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  have eq := count_set xs.toList v (show i < xs.toList.length by simpa using lt)
  simpa [total,Array.set!_eq_setIfInBounds] using eq
variable {i : Nat}
theorem add (h : (xs : Array (Option α))[i]?=some none) (v : α) : total (xs.set! i (some v))=total xs+1 := by
  simpa [count] using update xs h (some v)
theorem remove (h : (xs : Array (Option α))[i]?=some (some w)) : total (xs.set! i none)+1=total xs := by
  simpa [count] using update xs h none
theorem replace (h : (xs : Array (Option α))[i]?=some (some w)) (v : α) : total (xs.set! i (some v))=total xs := by
  simpa [count] using update xs h (some v)
theorem self (h : (xs : Array α)[i]?=some v) : xs.set! i v=xs := by
  obtain ⟨b,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,b]
theorem inside (h : (xs : Array (Option α))[i]?.join=some x) : xs[i]?=some (some x) := by
  cases eq : xs[i]? <;> simp_all

end Vive.Core.Reference.Library.Sparse.Occupancy
