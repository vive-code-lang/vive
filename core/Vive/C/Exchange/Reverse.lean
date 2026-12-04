-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Machine
import Vive.Core.Reference.Library.Rearrange.Segments

/-! Relate the width/2 turn loop to the source reversal even when
the interval has a single resident or an empty endpoint. -/
namespace Vive.C.Exchange
open Core.Reference.Library.Rearrange (swap_ends)

def swapAt (first width k : Nat) (xs : Array α) := Core.IndexedBuffer.swap xs (first+k) (first+width-1-k)

private theorem segment (pre mid post : List α) (start : first+k = pre.length) (size : 2*k+mid.length = width) :
    iter (swapAt first width) (pre ++ mid ++ post).toArray k (mid.length/2) =
      some (pre ++ mid.reverse ++ post).toArray := by
  cases mid with
  | nil => simp [iter]
  | cons x xs =>
    cases last : xs.getLast? with
    | none =>
      have := List.getLast?_eq_none_iff.mp last
      subst xs
      simp [iter]
    | some y =>
      obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp only [List.length_cons,List.length_append,List.length_nil] at size
      have target : first+width-1-k = pre.length + (ys.length+1) := by omega
      have count : (x::(ys++[y])).length/2 = ys.length/2+1 := by simp; omega
      have goal_ := segment (first := first) (width := width) (k := k+1) (pre++[y]) ys (x::post) (by simp; omega) (by omega)
      have pair : swapAt first width k (pre ++ (x::(ys++[y])) ++ post).toArray =
          some ((pre++[y])++ys++x::post).toArray := by
        simpa [swapAt,start,target] using swap_ends pre ys post x y
      rw [count,iter,pair]
      simpa using goal_
termination_by mid.length

theorem turns (xs : Array α) (inside : first+width ≤ xs.size) :
    iter (swapAt first width) xs 0 (width/2) = Core.IndexedBuffer.reverseRange xs first width := by
  let pre := xs.toList.take first
  let mid := (xs.toList.drop first).take width
  let post := (xs.toList.drop first).drop width
  have start : pre.length=first := by simp [pre]; omega
  have count : mid.length=width := by simp [mid]; omega
  have init : pre ++ mid ++ post = xs.toList := by
    unfold pre mid post
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have full := segment (k := 0) (first := first) (width := width) pre mid post (by simp [start]) (by simp [count])
  rw [init,Array.toArray_toList,count] at full
  simpa [Core.IndexedBuffer.reverseRange,inside,pre,mid,post] using full

end Vive.C.Exchange
