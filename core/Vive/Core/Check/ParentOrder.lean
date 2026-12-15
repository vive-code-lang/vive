-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Parents
import Vive.Analysis.ListCounts

/-! Both ways of combining parents give the declarative frame order. -/
namespace Vive.Core.Check

theorem ordered_unique {xs ys : List Nat} (a : xs.Pairwise (· ≤ ·)) (b : ys.Pairwise (· ≤ ·))
    (left : xs.Nodup) (right : ys.Nodup) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  exact (Analysis.ListCounts.perm_of_mem left right same).eq_of_sorted
    (fun _ _ _ _ => Nat.le_antisymm) a b

open LoanParents

private theorem interpose (hx : (zs ++ x :: xs).Pairwise (· < ·))
    (hy : (zs ++ y :: ys).Pairwise (· < ·)) (lt : x < (y : Nat)) :
    (zs ++ x :: y :: ys).Pairwise (· < ·) := by
  have below i (mem : i ∈ ys) := Nat.lt_trans lt
    (List.rel_of_pairwise_cons (List.pairwise_append.mp hy).2.1 mem)
  simp_all [List.pairwise_append]

private theorem merge_order (xs ys seen : List Nat)
    (hx : (seen.reverse ++ xs).Pairwise (· < ·))
    (hy : (seen.reverse ++ ys).Pairwise (· < ·)) :
    (merge xs ys seen).Pairwise (· < ·) := by
  fun_induction merge <;> rw [merge]
  case' case4 lt _ => have := interpose hx hy lt
  case' case5 ne ge _ =>
    have := interpose hy hx (by simp at ne; omega)
    simp only [if_neg ge]
  all_goals simp_all

theorem orderedParents_eq (n : Nat) (ps qs : List Nat) :
    SlotState.orderedParents n ps qs = (List.range n).filter (ps ++ qs).contains := by
  have shape : (SlotState.orderedParents n ps qs).Pairwise (· ≤ ·) ∧
      (SlotState.orderedParents n ps qs).Nodup := by
    unfold SlotState.orderedParents
    split
    · rename_i ordered
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ordered
      have asc := merge_order ps qs [] (canonical_spec left).1 (canonical_spec right).1
      exact ⟨asc.imp Nat.le_of_lt, asc.imp Nat.ne_of_lt⟩
    · let set := Std.HashSet.ofList (ps ++ qs)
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
