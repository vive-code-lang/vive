-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Transfer
import Vive.Core.Check.FlowTrace

/-! A join can preserve a partitioned home, discard scalar certainty
    or widen borrowed roots. It cannot create a new partition. -/
namespace Vive.Core.Check.Flow

private theorem ordinary_reader (h : Typing.reader s) : ordinary s := by
  cases s <;> first | rfl | contradiction

theorem join_cell (w : a.size = slots.size) (hit : joinLive slots a b = .ok merged) (i : Nat) :
    (merged.getD a)[i]! = a[i]! ∨ (a[i]! ≠ b[i]! ∧ ordinary (merged.getD a)[i]!) := by
  obtain ⟨size,_,each⟩ := joinLive_selected w hit
  by_cases inside : i < slots.size
  · have chosen := each i inside
    by_cases same : a[i]! = b[i]!
    · simp [Join.choose,same] at chosen
      exact .inl (chosen.symm.trans same.symm)
    rcases Join.new_choice chosen with equal | val | read
    · exact .inl equal
    · exact .inr ⟨same,by rw [val]; rfl⟩
    · exact .inr ⟨same,ordinary_reader read⟩
  left
  rw [getElem!_def,getElem!_def,getElem?_neg (merged.getD a) i (by omega),getElem?_neg a i (by omega)]

theorem Placed.join (valid : Placed c a) (w : a.size = slots.size) (hit : joinLive slots a b = .ok merged) :
    Placed c (merged.getD a) := by
  intro i
  rcases join_cell w hit i with same | change_
  · rw [same]; exact valid i
  exact .inl change_.2

theorem Edited.join (step : Edited c op a b) (w : a.size = slots.size) (hit : joinLive slots a b = .ok merged) :
    Edited c op a (merged.getD a) := by
  constructor
  intro i
  rcases join_cell w hit i with same | ⟨diff,plain⟩
  · exact .inl same
  obtain ⟨touch,_⟩ := (step.cell i).resolve_left (Ne.symm diff)
  exact .inr ⟨touch,.inl plain⟩

theorem outcomes_edits (layout : Paired c.scope op) (width : s.size = c.slots.size)
    (step : outcomes c pc s loans op = .ok (a,b)) : Edited c.scope op s a ∧ Edited c.scope op s b := by
  obtain ⟨failure,done,refusal⟩ := transferred step
  obtain ⟨left,right⟩ := transfer_edits layout done
  refine ⟨left,?_⟩
  unfold Refusal at refusal
  split at refusal
  · obtain ⟨merge,hit,rfl⟩ := refusal
    exact right.join width hit
  rw [refusal]
  exact right

end Vive.Core.Check.Flow
