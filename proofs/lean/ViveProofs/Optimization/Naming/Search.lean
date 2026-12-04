-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Search

/-! Exact lower bound and last write at every position in a sorted column. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Prefix (p : Nat → Bool) (n : Nat) : Prop := ∀ i j, i ≤ j → j < n → p j → p i

theorem divide (sorted : Prefix p n) (lo hi : Nat) (range_ : lo ≤ hi) (bound : hi ≤ n)
    (low : ∀ i, i < lo → p i) (high : ∀ j, hi ≤ j → j < n → ¬p j) :
    boundary p lo hi ≤ n ∧ ∀ j < n, p j ↔ j < boundary p lo hi := by
  rw [boundary]
  split
  · rename_i nonempty
    dsimp only
    let mid := (lo+hi)/2
    have inside : mid < n := by omega
    split
    · rename_i hit
      exact divide sorted (mid+1) hi (by omega) bound (fun i le => sorted _ _ (by omega) inside hit) high
    rename_i miss
    exact divide sorted lo mid (by omega) (by omega) low (fun j le upper yes => miss (sorted _ _ le upper yes))
  rename_i empty
  exact ⟨by omega,fun j upper => ⟨fun yes => by
    apply Decidable.byContradiction
    intro beyond
    exact high j (by omega) upper yes,low j⟩⟩
termination_by hi - lo
decreasing_by all_goals simp_wf; omega

theorem cut (sorted : Prefix p n) : boundary p 0 n ≤ n ∧ ∀ j < n, p j ↔ j < boundary p 0 n :=
  divide sorted _ _ (by omega) (by omega) (by omega) (by omega)

private theorem reverse_some {p : α → Bool} (xs : List α) (i : Nat) (hi : i < xs.length) (here : p xs[i])
    (later : ∀ j, i < j → (h : j < xs.length) → ¬p xs[j]) : xs.reverse.find? p = some xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have no : xs.reverse.find? p = none := List.find?_eq_none.mpr (by
        intro v mem
        obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp mem)
        exact later (j+1) (by omega) (by simp [h]))
      change p x = true at here
      simp [List.find?_append,no,here]
    | succ i =>
      have bound : i < xs.length := by simpa using hi
      have tail := ih i bound here (fun j lt h => later (j+1) (by omega) (by simp [h]))
      simp [List.find?_append,tail]

def Ordered [Inhabited α] (writes : Array (Nat × α)) : Prop :=
  ∀ (i j : Nat), i ≤ j → j < writes.size → writes[i]!.1 ≤ writes[j]!.1

def within (head pc : Nat) (r : Nat × α) : Bool := head ≤ r.1 && r.1 < pc

private theorem reverse_none [Inhabited α] (xs : Array (Nat × α)) (none_ : ∀ i < xs.size, ¬within h pc xs[i]!) :
    xs.toList.reverse.find? (within h pc) = none := List.find?_eq_none.mpr (by
  intro v mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp mem)
  have hi : j < xs.size := hj
  simpa [getElem!_pos xs j hi] using none_ j hi)

/-- The binary search returns the last matching record, including the
    last record among tied instruction numbers. -/
theorem latest [Inhabited α] (writes : Array (Nat × α)) (sorted : Ordered writes) :
    latest? writes head pc = writes.toList.reverse.find? (within head pc) := by
  let p := fun (i : Nat) => decide (writes[i]!.1 < pc)
  let stop := boundary p 0 writes.size
  have pre : Prefix p writes.size := fun i j le hi yes => decide_eq_true (Nat.lt_of_le_of_lt (sorted i j le hi) (of_decide_eq_true yes))
  obtain ⟨bound,eq⟩ := cut pre
  change stop ≤ writes.size at bound
  have spec (j : Nat) (hi : j < writes.size) : writes[j]!.1 < pc ↔ j < stop := by simpa [p,stop] using eq j hi
  change (if stop == 0 then none else if head ≤ writes[stop-1]!.1 then some writes[stop-1]! else none) = _
  by_cases empty : stop = 0
  · simp only [empty,beq_self_eq_true,if_true]
    symm; apply reverse_none
    intro j hi mem
    have lt := (spec j hi).mp (of_decide_eq_true (Bool.and_eq_true_iff.mp mem).2)
    omega
  rw [if_neg (mt eq_of_beq empty)]
  let k := stop-1
  have hi : k < writes.size := by omega
  split
  · rename_i is_
    have here : within head pc writes[k]! := by
      change head ≤ writes[k]!.1 at is_
      simp [within,is_,(spec k hi).mpr (by omega)]
    have later : ∀ j, k < j → (h : j < writes.toList.length) → ¬ within head pc writes.toList[j] := by
      intro j lt upper match_
      have bound_ : j < writes.size := upper
      have yes : within head pc writes[j]! := by simpa [getElem!_pos writes j bound_] using match_
      have := (spec j upper).mp (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2)
      omega
    have found := reverse_some (p:=within head pc) writes.toList k hi (by simpa [getElem!_pos writes k hi] using here) later
    change some writes[k]! = _
    simpa [getElem!_pos writes k hi] using found.symm
  rename_i miss
  symm; apply reverse_none
  intro j h yes
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at yes
  have lt := (spec j h).mp yes.2
  exact miss (Nat.le_trans yes.1 (sorted _ _ (by omega) hi))

end ViveProofs.Optimization.Naming
