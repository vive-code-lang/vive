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

private theorem reversed [Inhabited α] (xs : Array α) (j : Nat) (h : j < xs.toList.reverse.length) :
    xs.toList.reverse[j] = xs[xs.size-1-j]! := by
  rw [List.getElem_reverse]
  have hi : j < xs.size := by simpa using h
  simp [getElem!_pos xs (xs.size-1-j) (Nat.sub_one_sub_lt_of_lt hi)]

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
  have pre : Prefix p writes.size := fun i j le hi yes => decide_eq_true (Nat.lt_of_le_of_lt (sorted i j le hi) (of_decide_eq_true yes))
  unfold latest?
  split
  case isFalse empty =>
    symm; exact reverse_none writes (by intros; omega)
  rename_i first
  split
  case isFalse empty =>
    symm; apply reverse_none
    intro j hi mem
    have := pre 0 j (by omega) hi (Bool.and_eq_true_iff.mp mem).2
    simp [p,getElem!_pos writes 0 first,empty] at this
  rename_i hit
  let stop := boundary p 1 writes.size
  have low (i : Nat) (hi : i < 1) : p i := by
    simpa [p,show i = 0 by omega,getElem!_pos writes 0 first] using hit
  obtain ⟨bound,eq⟩ := divide pre 1 writes.size first (Nat.le_refl _) low (by omega)
  change stop ≤ writes.size at bound
  have spec (j : Nat) (hi : j < writes.size) : writes[j]!.1 < pc ↔ j < stop := by simpa [p,stop] using eq j hi
  have nonempty : 0 < stop := (eq 0 first).mp (low 0 (by omega))
  change (if head ≤ writes[stop-1]!.1 then some writes[stop-1]! else none) = _
  let k := stop-1
  have hi : k < writes.size := by omega
  split
  · rename_i is_
    have here : within head pc writes[k]! := by
      change head ≤ writes[k]!.1 at is_
      simp [within,is_,(spec k hi).mpr (by omega)]
    change some writes[k]! = _
    symm; apply List.find?_eq_some_iff_getElem.mpr
    let r := writes.size-1-k
    refine ⟨here,r,by simp; omega,?_,?_⟩
    · rw [reversed,show writes.size-1-r = k by omega]
    intro j hj
    rw [reversed]
    have beyond : ¬writes[writes.size-1-j]!.1 < pc := mt (spec _ (by omega)).mp (by omega)
    simp [within,beyond]
  rename_i miss
  symm; apply reverse_none
  intro j h yes
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at yes
  have lt := (spec j h).mp yes.2
  exact miss (Nat.le_trans yes.1 (sorted _ _ (by omega) hi))

end ViveProofs.Optimization.Naming
