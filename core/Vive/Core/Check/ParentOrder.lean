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
  obtain ⟨ordered, _, first⟩ := List.pairwise_append.mp hx
  obtain ⟨_, right, later⟩ := List.pairwise_append.mp hy
  refine List.pairwise_append.mpr ⟨ordered, .cons ?_ right, ?_⟩
  · rw [List.forall_mem_cons]
    exact ⟨lt, fun i h => Nat.lt_trans lt (List.rel_of_pairwise_cons right h)⟩
  · intro i hi
    rw [List.forall_mem_cons]
    exact ⟨first i hi x List.mem_cons_self, later i hi⟩

private theorem merge_order (xs ys seen : List Nat)
    (hx : (seen.reverse ++ xs).Pairwise (· < ·))
    (hy : (seen.reverse ++ ys).Pairwise (· < ·)) :
    (merge xs ys seen).Pairwise (· < ·) := by
  fun_induction merge with
  | case1 => rw [merge, List.reverseAux_eq]; exact hy
  | case2 => rw [merge, List.reverseAux_eq] <;> assumption
  | case3 seen x xs y ys eq ih =>
    rw [merge, if_pos eq]
    cases eq_of_beq eq
    apply ih
    · simpa using hx
    · simpa using hy
  | case4 seen x xs y ys ne lt ih =>
    rw [merge, if_neg ne, if_pos lt]
    apply ih
    · simpa using hx
    · simpa using interpose hx hy lt
  | case5 seen x xs y ys ne ge ih =>
    rw [merge, if_neg ne, if_neg ge]
    have lt : y < x := by simp at ne; omega
    apply ih
    · simpa using interpose hy hx lt
    · simpa using hy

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
