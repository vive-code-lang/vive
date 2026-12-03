-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Delta

/-! A group writes each listed slot with its own specified value.
    The order within this group is immaterial even with repeated slots. -/
namespace Vive.Core.Typing

def fillGroup (s : Frame) (xs : List Nat) (w : Nat → SlotState) :=
  xs.foldl (fun a i => a.setIfInBounds i (w i)) s

@[simp] theorem group_apply : applyChanges s (group xs w) = fillGroup s xs w := by
  unfold group applyChanges fillGroup
  rw [List.foldl_map]
  apply (List.reverse_perm _).foldl_eq'
  intro i _ j _ f
  by_cases eq : i = j
  · rw [eq]
  exact Array.setIfInBounds_comm _ _ eq

theorem group_comm (h : i ∉ xs ∨ v = w i) :
    fillGroup (s.setIfInBounds i v) xs w = (fillGroup s xs w).setIfInBounds i v := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih =>
    have same : (s.setIfInBounds i v).setIfInBounds j (w j) = (s.setIfInBounds j (w j)).setIfInBounds i v := by
      by_cases eq : i = j
      · subst j
        rw [h.resolve_left (by simp)]
      exact Array.setIfInBounds_comm _ _ eq
    change fillGroup ((s.setIfInBounds i v).setIfInBounds j (w j)) xs w = _
    rw [same,ih]
    · rfl
    exact h.imp_left fun ne member => ne (List.mem_cons_of_mem _ member)

@[simp] theorem apply_tail (front : List (Nat × SlotState)) :
    applyChanges s (front ++ [(i,v)]) = (applyChanges s front).setIfInBounds i v := by
  unfold applyChanges
  rw [List.foldl_append]
  rfl

end Vive.Core.Typing
