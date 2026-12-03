-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Ranges
import Vive.Core.Optimize.Initialization.WrittenFacts

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

def Bounded (n : Nat) (rs : ZeroRanges) := ∀ r ∈ rs, r.1 < r.2 ∧ r.2 ≤ n

theorem sorted (key : α → Nat) (xs : List α) :
    (xs.mergeSort (fun a b => key a ≤ key b)).Pairwise (fun a b => key a ≤ key b) := by
  simpa only [decide_eq_true_eq] using List.sorted_mergeSort (le := fun a b => decide (key a ≤ key b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) xs

@[simp] theorem covered_cons : Covered (r::rs) k ↔ Includes r k ∨ Covered rs k := by simp [Covered]

private theorem add_bounds (valid : Bounded n rs) (end_ : b ≤ n) :
    Bounded n (if a < b then (a,b)::rs else rs) := by
  split
  · exact List.forall_mem_cons.mpr ⟨⟨by assumption,end_⟩,valid⟩
  · exact valid

private theorem add_cell {a b : Nat} :
    Covered (if a < b then (a,b)::rs else rs) k ↔ (a ≤ k ∧ k < b) ∨ Covered rs k := by
  split
  · exact covered_cons
  · have no : ¬(a ≤ k ∧ k < b) := by omega
    simp [no]

theorem gaps_bounds (valid : Bounded n acc) (limit : ∀ i ∈ xs, i < n) :
    Bounded n (Observed.gaps n first xs acc) := by
  induction xs generalizing first acc with
  | nil => exact add_bounds valid (Nat.le_refl _)
  | cons i xs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp limit
    exact ih (add_bounds valid (Nat.le_of_lt head)) rest

/-- A complement sweep produces all remaining words after its cursor
    except the listed ones. The cursor may just follow a repeated index. -/
theorem gaps_cells {xs : List Nat} (sorted : xs.Pairwise (· ≤ ·))
    (inside : ∀ i ∈ xs, first ≤ i+1 ∧ i < n) :
    Covered (Observed.gaps n first xs acc) k ↔
      (first ≤ k ∧ k < n ∧ k ∉ xs) ∨ Covered acc k := by
  induction xs generalizing first acc with
  | nil => simp [Observed.gaps,add_cell]
  | cons i xs ih =>
    obtain ⟨lo,ordered⟩ := List.pairwise_cons.mp sorted
    obtain ⟨⟨cursor,end_⟩,bounds⟩ := List.forall_mem_cons.mp inside
    have next : ∀ j ∈ xs, i+1 ≤ j+1 ∧ j < n := fun j hj => ⟨Nat.succ_le_succ (lo j hj),(bounds j hj).2⟩
    rw [Observed.gaps,ih ordered next,add_cell]
    have gap : (i+1 ≤ k ∧ k < n ∧ k ∉ xs) ∨ (first ≤ k ∧ k < i) ↔ first ≤ k ∧ k < n ∧ k ∉ i::xs := by
      simp only [List.mem_cons,not_or]
      by_cases mem : k ∈ xs
      · have bound := lo k mem
        simp [mem]
        omega
      · simp [mem]
        omega
    rw [←or_assoc,gap]

theorem complement (valid : Written.Normal w n) :
    Covered (Observed.gaps n w.contiguous w.other.toList.mergeSort acc) k ↔
      (k < n ∧ ¬w.contains k) ∨ Covered acc k := by
  have order : w.other.toList.mergeSort.Pairwise (· ≤ ·) := sorted id _
  have bounds : ∀ j ∈ w.other.toList.mergeSort, w.contiguous ≤ j+1 ∧ j < n := by
    intro j h
    have p := valid.2 j (Std.HashSet.mem_toList.mp (List.mem_mergeSort.mp h))
    omega
  rw [gaps_cells order bounds,Written.has]
  simp [List.mem_mergeSort,Std.HashSet.mem_toList,not_or,and_left_comm]

end Vive.Compiler.Optimization.OwnerDefaults.Producer
