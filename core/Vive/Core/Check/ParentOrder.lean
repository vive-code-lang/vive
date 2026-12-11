-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.State
import Vive.Analysis.ListCounts

/-! Sorting only the retained parents gives the declarative frame order. -/
namespace Vive.Core.Check

theorem ordered_unique {xs ys : List Nat} (a : xs.Pairwise (· ≤ ·)) (b : ys.Pairwise (· ≤ ·))
    (left : xs.Nodup) (right : ys.Nodup) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  exact (Analysis.ListCounts.perm_of_mem left right same).eq_of_sorted
    (fun _ _ _ _ => Nat.le_antisymm) a b

theorem orderedParents_eq (n : Nat) (ps : List Nat) :
    SlotState.orderedParents n ps = (List.range n).filter ps.contains := by
  have shape : (SlotState.orderedParents n ps).Pairwise (· ≤ ·) ∧
      (SlotState.orderedParents n ps).Nodup := by
    unfold SlotState.orderedParents
    split
    · simp
    · split <;> simp
    · let set := Std.HashSet.ofList ps
      have distinct : set.toList.Nodup := by
        simpa only [List.Nodup,beq_eq_false_iff_ne] using set.distinct_toList
      constructor
      · simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
          (by intros; simp_all; omega) (by intros; simp; omega) (set.toList.filter (· < n))
      · exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.filter_sublist.nodup distinct)
  refine ordered_unique shape.1 (List.pairwise_le_range.filter _) shape.2
    (List.filter_sublist.nodup List.nodup_range) ?_
  intro i
  simp [SlotState.mem_orderedParents,and_comm]

end Vive.Core.Check
