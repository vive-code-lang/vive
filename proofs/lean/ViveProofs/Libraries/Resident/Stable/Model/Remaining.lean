-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Plan

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- Number of plan positions yet to be fixed. Each exchange fixes
    its current destination, including when residents have equal keys. -/
def remaining (src : IndexMap) : Nat → Nat
  | 0 => 0
  | n+1 => remaining src n + (if src n = n then 0 else 1)

namespace Remaining

theorem limit (src : IndexMap) (n : Nat) : remaining src n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => unfold remaining; split <;> omega

theorem outside (away : n ≤ i) : remaining (reset src i) n = remaining src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have none_ : reset src i n = src n := if_neg (by omega)
    rw [remaining,remaining,none_,ih (by omega)]

theorem decrease (hit : i < n) (needed : src i ≠ i) :
    remaining (reset src i) n + 1 = remaining src n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases here : i = n
    · subst i
      rw [remaining,remaining,outside (Nat.le_refl n),show reset src n n = n from if_pos rfl,if_pos rfl,if_neg needed]
    · have no : reset src i n = src n := if_neg (Ne.symm here)
      rw [remaining,remaining,no]
      have step := ih (by omega)
      omega

theorem bounded (hit : i < n) : remaining (reset src i) n ≤ remaining src n := by
  by_cases eq : src i = i
  · have same : reset src i = src := by
      funext j
      by_cases e : j = i <;> simp [reset,e,eq]
    rw [same]; exact Nat.le_refl _
  · have := decrease hit eq
    omega

end Remaining

end ViveProofs.Libraries.Resident.Stable
