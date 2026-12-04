-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer

/-! The two cursors split a vector into the elements before the range,
the range itself and the elements after it. -/
namespace Vive.Core.Reference.Library.Rearrange

def between (xs : List α) (i j : Nat) := (xs.drop i).take (j-i)

theorem divide (xs : List α) (ordered : i ≤ j) :
    xs.take i ++ between xs i j ++ xs.drop j = xs := by
  unfold between
  have suffix : xs.drop j = (xs.drop i).drop (j-i) := by simp [List.drop_drop,Nat.add_sub_of_le ordered]
  rw [suffix,List.append_assoc,List.take_append_drop,List.take_append_drop]

theorem width (xs : List α) (fits : j ≤ xs.length) : (between xs i j).length = j-i := by
  simp only [between,List.length_take,List.length_drop]
  omega

def reversed (xs : List α) (i j : Nat) :=
  xs.take i ++ (between xs i j).reverse ++ xs.drop j

def rotated (xs : List α) (i k j : Nat) :=
  xs.take i ++ between xs k j ++ between xs i k ++ xs.drop j

theorem reversed_segment (pre mid post : List α) :
    reversed (pre ++ mid ++ post) pre.length (pre.length + mid.length) = pre ++ mid.reverse ++ post := by
  simp [reversed,between,Nat.add_sub_cancel_left,← List.drop_drop]

theorem rotated_segments (pre a b post : List α) :
    rotated (pre ++ a ++ b ++ post) pre.length (pre.length + a.length) (pre.length + a.length + b.length) =
      pre ++ b ++ a ++ post := by
  simp [rotated,between,Nat.add_sub_cancel_left,← List.drop_drop]

/-- Exchange the endpoints of the unvisited part during one loop iteration. -/
theorem swap_ends (pre rest post : List α) (a b : α) :
    IndexedBuffer.swap (pre ++ a :: (rest ++ b :: post)).toArray pre.length (pre.length + (rest.length + 1)) =
      some (pre ++ b :: (rest ++ a :: post)).toArray := by
  have left : pre.length < (pre ++ a :: (rest ++ b :: post)).toArray.size := by simp
  have right : pre.length + (rest.length+1) < (pre ++ a :: (rest ++ b :: post)).toArray.size := by simp
  rw [IndexedBuffer.swap,dif_pos left,dif_pos right]
  congr 1
  apply Array.toList_inj.mp
  simp [Array.swap,Nat.add_sub_cancel_left,List.set_append]

end Vive.Core.Reference.Library.Rearrange
