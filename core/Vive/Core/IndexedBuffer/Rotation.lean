-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations

/-! Exact ordering and refusal for rotation of two adjacent occupied runs. -/
namespace Vive.Core.IndexedBuffer

private theorem all_window (cells : Array α) (first stop : Nat) (p : α → Bool) :
    cells.all p first stop = ((cells.toList.drop first).take (stop - first)).all p := by
  change _ = (cells.toList.extract first stop).all p
  rw [←Array.toList_extract,Array.all_toList]
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_iff_forall,Array.all_eq_true]
  constructor
  · intro h i hit
    rw [Array.getElem_extract]
    simp only [Array.size_extract] at hit
    apply h
    omega
  · intro h i hi bounds
    have hit : i - first < (cells.extract first stop).size := by simp; omega
    simpa only [Array.getElem_extract, Nat.add_sub_of_le bounds.1] using h (i - first) hit

theorem rotateOccupied_eq (cells : Array (Option α)) (first cut stop : Nat) :
    rotateOccupied cells first cut stop =
      let tail := cells.toList.drop first
      let region := tail.take (stop-first)
      if first ≤ cut ∧ cut ≤ stop ∧ stop ≤ cells.size ∧ region.all Option.isSome then
        let k := cut-first
        some ((cells.toList.take first ++ (region.drop k ++ region.take k) ++ tail.drop (stop-first)).toArray)
      else none := by
  simp only [rotateOccupied,all_window]
  split
  · rename_i h
    congr 1
    apply Array.toList_inj.mp
    simp [splice,Array.take,Array.drop,List.extract,List.take_of_length_le,List.drop_take,List.take_take,
      Nat.add_sub_of_le h.1, Nat.add_sub_of_le (Nat.le_trans h.1 h.2.1),
      show min (cut-first) (stop-first) = cut-first by omega,show stop-first-(cut-first)=stop-cut by omega]
  · rfl

end Vive.Core.IndexedBuffer
