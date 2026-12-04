-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.RotateCalls

/-! The guards establish an ordered triple within the live residents.
They return immediately when either side of the split is empty. -/
namespace Vive.Core.Reference.Library.Rearrange.Rotate
open Machine

def Range.inspected (r : Range) (xs : List Value) := r.slots xs (word xs.length.toUInt64)
abbrev Range.ordered (r : Range) (n : Nat) := r.first.toNat ≤ r.middle.toNat ∧ r.middle.toNat ≤ r.stop.toNat ∧ r.stop.toNat ≤ n
abbrev Range.empty (r : Range) := r.first = r.middle ∨ r.middle = r.stop

variable {r : Range} {xs : List Value}

private theorem measure :
    runOp policy (r.slots xs) m (.len 4 0) = .ok ⟨true,r.inspected xs,m⟩ := by
  have len : xs.toArray.size = xs.length := by simp
  conv => rhs; unfold Range.inspected; rw [← len]
  rfl

private theorem left :
    runOp policy (r.inspected xs) m (.cmp .le (.reg 1) (.reg 2)) =
      .ok ⟨decide (r.first.toNat ≤ r.middle.toNat),r.inspected xs,m⟩ := by
  rw [← cmp_le r.first.toNat_lt r.middle.toNat_lt]
  simp only [UInt64.ofNat_toNat]
  rfl

private theorem right :
    runOp policy (r.inspected xs) m (.cmp .le (.reg 2) (.reg 3)) =
      .ok ⟨decide (r.middle.toNat ≤ r.stop.toNat),r.inspected xs,m⟩ := by
  rw [← cmp_le r.middle.toNat_lt r.stop.toNat_lt]
  simp only [UInt64.ofNat_toNat]
  rfl

private theorem fits (bound : xs.length < UInt64.size) :
    runOp policy (r.inspected xs) m (.cmp .le (.reg 3) (.reg 4)) =
      .ok ⟨decide (r.stop.toNat ≤ xs.length),r.inspected xs,m⟩ := by
  rw [← cmp_le r.stop.toNat_lt bound]
  simp only [UInt64.ofNat_toNat]
  rfl

private theorem boundaryLeft :
    runOp policy (r.inspected xs) m (.cmp .eq (.reg 1) (.reg 2)) =
      .ok ⟨r.first == r.middle,r.inspected xs,m⟩ := rfl

private theorem boundaryRight :
    runOp policy (r.inspected xs) m (.cmp .eq (.reg 2) (.reg 3)) =
      .ok ⟨r.middle == r.stop,r.inspected xs,m⟩ := rfl

private theorem inspect (h : Certificate p q) :
    exec p policy (n+2) (frame q (r.args xs)) [] m =
      run p policy q m n (if r.first.toNat ≤ r.middle.toNat then 2 else 10) (r.inspected xs) := by
  rw [frame,entry_vacant_locals h.body.vacant]
  change run p policy q m (n+2) 0 (r.slots xs) = _
  rw [step (h.body.site 0) measure,if_pos rfl,step (h.body.site 1) left]
  simp

def refusal (i k j : Nat) := if i ≤ k then (if k ≤ j then 5 else 4) else 3

theorem Certificate.rejects (h : Certificate p q) (bound : xs.length < UInt64.size) (invalid : ¬ r.ordered xs.length) :
    Returns p policy (refusal r.first.toNat r.middle.toNat r.stop.toNat) (frame q (r.args xs)) m false (r.args xs) m := by
  refine ⟨r.inspected xs,?_,rfl⟩
  unfold refusal
  by_cases first : r.first.toNat ≤ r.middle.toNat
  · rw [if_pos first]
    by_cases last : r.middle.toNat ≤ r.stop.toNat
    · have bad : ¬r.stop.toNat ≤ xs.length := fun fits => invalid ⟨first,last,fits⟩
      rw [if_pos last,inspect h,if_pos first,step (h.body.site 2) right,if_pos (decide_eq_true last),
          step (h.body.site 3) (fits bound),if_neg (by simpa using bad),ret (h.body.site 10)]
    · rw [if_neg last,inspect h,if_pos first,step (h.body.site 2) right,if_neg (by simpa using last),ret (h.body.site 10)]
  · rw [if_neg first,inspect h,if_neg first,ret (h.body.site 10)]

theorem Certificate.refuses (h : Certificate p q) (bound : xs.length < UInt64.size) (invalid : ¬ r.ordered xs.length) :
    Returns p policy 5 (frame q (r.args xs)) m false (r.args xs) m := by
  exact (h.rejects bound invalid).extend (by unfold refusal; split <;> first | omega | split <;> omega)

private theorem accept (h : Certificate p q) (bound : xs.length < UInt64.size) (order : r.ordered xs.length) :
    exec p policy (n+4) (frame q (r.args xs)) [] m = run p policy q m n 4 (r.inspected xs) := by
  rw [inspect h,if_pos order.1,step (h.body.site 2) right,if_pos (decide_eq_true order.2.1),
      step (h.body.site 3) (fits bound),if_pos (decide_eq_true order.2.2)]

theorem Certificate.skips (h : Certificate p q) (bound : xs.length < UInt64.size)
    (order : r.ordered xs.length) (empty : r.empty) :
    Returns p policy (if r.first.toNat = r.middle.toNat then 6 else 7) (frame q (r.args xs)) m true (r.args xs) m := by
  refine ⟨r.inspected xs,?_,rfl⟩
  by_cases first : r.first = r.middle
  · rw [if_pos (congrArg UInt64.toNat first),accept h bound order,step (h.body.site 4) boundaryLeft,
        if_pos (by simp [first]),ret (h.body.site 9)]
  · have end_ := empty.resolve_left first
    rw [if_neg (mt UInt64.toNat_inj.mp first),accept h bound order,step (h.body.site 4) boundaryLeft,
        if_neg (by simpa using first),step (h.body.site 5) boundaryRight,if_pos (by simp [end_]),ret (h.body.site 9)]

theorem Certificate.skip (h : Certificate p q) (bound : xs.length < UInt64.size)
    (order : r.ordered xs.length) (empty : r.empty) :
    Returns p policy 7 (frame q (r.args xs)) m true (r.args xs) m := by
  exact (h.skips bound order empty).extend (by split <;> omega)

theorem Certificate.enter (h : Certificate p q) (bound : xs.length < UInt64.size)
    (order : r.ordered xs.length) (visit : ¬r.empty) :
    exec p policy (n+6) (frame q (r.args xs)) [] m = run p policy q m n 6 (r.inspected xs) := by
  have first : r.first ≠ r.middle := fun e => visit (.inl e)
  have last : r.middle ≠ r.stop := fun e => visit (.inr e)
  rw [accept h bound order,step (h.body.site 4) boundaryLeft,if_neg (by simpa using first),
      step (h.body.site 5) boundaryRight,if_neg (by simpa using last)]

end Vive.Core.Reference.Library.Rearrange.Rotate
