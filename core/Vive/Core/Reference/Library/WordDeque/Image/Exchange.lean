-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Rotation
import Vive.Core.Reference.Library.WordDeque.Image.Blocks

/-! The checked occupied-range rotation exchanges adjacent runs
    in one storage operation. The prefix and suffix stay vacant. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Image.Blocks
open IndexedBuffer
variable {cap a : Nat} {xs ys : List α}

private def filled (xs : List α) := xs.map (some ∘ Resident.value)
private def pad (n : Nat) := List.replicate n (none : Option Value)
private def packed (cap a : Nat) (xs : List α) :=
  pad a ++ filled xs ++ pad (cap-(a+xs.length))

@[simp] private theorem size_pad (a) : (pad a).length = a := List.length_replicate ..
@[simp] private theorem size_filled (xs : List α) : (filled xs).length = xs.length := List.length_map ..
@[simp] private theorem filled_append (xs ys : List α) : filled (xs++ys) = filled xs ++ filled ys := List.map_append ..
@[simp] private theorem live (xs : List α) : (filled xs).all Option.isSome := by simp [filled,List.all_eq_true]

private theorem exact_size (h : a+xs.length ≤ cap) : (packed cap a xs).length = cap := by simp [packed]; omega
private theorem physical (h : a+xs.length ≤ cap) : (single cap a xs).cells = (packed cap a xs).toArray := by
  have n := exact_size h
  apply Array.ext
  · rw [size,List.size_toArray,n]; rfl
  · intro i lt b
    have fit : i < cap := by rw [size] at lt; exact lt
    rw [atIndex (single cap a xs) i fit]
    change (if a ≤ i then xs[i-a]? else none).map Resident.value = (packed cap a xs)[i]
    unfold packed pad filled
    by_cases left : i < a
    · simp [left,Nat.not_le.mpr left]
    by_cases right : i-a < xs.length
    · simp [left,right,Nat.le_of_not_gt left]
    · have miss : xs[i-a]? = none := getElem?_neg xs _ right
      simp [left,right,Nat.le_of_not_gt left,miss]
      rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt right),List.getElem_replicate]

private theorem prefix_take (a) (xs : List (Option Value)) : (pad a ++ xs).take a = pad a := by simp
private theorem prefix_drop (a) (xs : List (Option Value)) : (pad a ++ xs).drop a = xs := by simp
private theorem block_take (xs : List α) (ys : List (Option Value)) : (filled xs ++ ys).take xs.length = filled xs := by simp
private theorem block_drop (xs : List α) (ys : List (Option Value)) : (filled xs ++ ys).drop xs.length = ys := by simp

theorem exchange (h : a+xs.length+ys.length ≤ cap) :
    rotateOccupied (single cap a (xs++ys)).cells a (a+xs.length) (a+(xs++ys).length) =
      some (single cap a (ys++xs)).cells := by
  have ab : a+(xs++ys).length ≤ cap := by simp; omega
  have ba : a+(ys++xs).length ≤ cap := by simp; omega
  have rev : ys.length+xs.length = xs.length+ys.length := Nat.add_comm ..
  rw [physical ab,physical ba]
  simp only [rotateOccupied_eq,List.size_toArray,exact_size ab,List.toList_toArray,Nat.add_sub_cancel_left]
  have good : a+(xs.length+ys.length) ≤ cap := by omega
  simp only [packed,List.append_assoc,prefix_take,prefix_drop,block_take,block_drop,live]
  simp only [filled_append,block_drop,block_take]
  simp [good,rev]

theorem run (h : a+xs.length+ys.length ≤ cap)
    (slot : Holds f idx (single cap a (xs++ys)))
    (first : Address f x a) (cut : Address f y (a+xs.length)) (stop : Address f z (a+(xs++ys).length)) :
    runOp policy f mem (.srotate idx x y z) =
      .ok ⟨true,f.set! idx (some (single cap a (ys++xs)).storage),mem⟩ := by
  obtain ⟨u,first,ua⟩ := first
  obtain ⟨v,cut,vb⟩ := cut
  obtain ⟨w,stop,wc⟩ := stop
  simp only [runOp,slot.indexed,first,cut,stop,ua,vb,wc,exchange h,bind,Except.bind,pure,Except.pure]
  have sz : (single cap a (xs++ys)).count = (single cap a (ys++xs)).count := by simp [single,Nat.add_comm]
  rw [sz]; rfl
end Image.Blocks

end Vive.Core.Reference.Library.WordDeque
