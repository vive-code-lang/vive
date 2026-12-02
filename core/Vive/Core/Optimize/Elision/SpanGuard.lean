-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Iteration

namespace Vive.Core.Loops.Span
variable {base : Nat}

def first (s : Span) (base : Nat) :=
  let product := base * s.scale.natAbs
  if s.scale < 0 then s.offset.natAbs - product
  else if s.offset < 0 then product - s.offset.natAbs else product + s.offset.natAbs

/-- The unsigned tests used by vv_loop_span and vv_loop_offset. -/
def checkedStart (s : Span) (base : Nat) :=
  let product := base * s.scale.natAbs
  if s.scale < 0 then 0 ≤ s.offset ∧ base ≤ s.offset.natAbs / s.scale.natAbs
  else (s.scale = 0 ∨ base ≤ (UInt64.size-1) / s.scale.natAbs) ∧
    (if s.offset < 0 then s.offset.natAbs ≤ product else s.offset.natAbs ≤ UInt64.size-1-product)

private theorem product_le (fit : k = 0 ∨ x ≤ total/k) : x*k ≤ total := by
  cases k with
  | zero => simp
  | succ n =>
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (fit.resolve_left (by omega))

theorem start_fits (s : Span) (offset : s.offset.natAbs < UInt64.size)
    (accepted : s.checkedStart base) :
    s.first base < UInt64.size ∧ s.index base 0 = (s.first base : Int) := by
  unfold checkedStart at accepted
  simp only [first,index,Int.natCast_zero,Int.mul_zero,Int.add_zero]
  by_cases neg : s.scale < 0
  · simp only [if_pos neg] at accepted ⊢
    have room := product_le (k := s.scale.natAbs) (.inr accepted.2)
    have product : ((base*s.scale.natAbs : Nat) : Int) = - (s.scale * (base : Int)) := by
      rw [Int.natCast_mul,show (s.scale.natAbs : Int) = -s.scale by omega, Int.mul_neg,Int.mul_comm]
    omega
  · simp only [if_neg neg] at accepted ⊢
    have room : base * s.scale.natAbs ≤ UInt64.size-1 := by
      apply product_le
      rcases accepted.1 with z | high
      · left; simp [z]
      · exact .inr high
    have product : ((base*s.scale.natAbs : Nat) : Int) = s.scale * (base : Int) := by
      rw [Int.natCast_mul,show (s.scale.natAbs : Int) = s.scale by omega,Int.mul_comm]
    by_cases down : s.offset < 0 <;> simp only [down,if_true,if_false] at accepted ⊢ <;> omega

def divided (s : Span) (base count extent : Nat) :=
  let first := s.first base
  let remaining := if s.step < 0 then first else extent - first - s.width
  count = 0 ∨ (s.checkedStart base ∧ first ≤ extent ∧ s.width ≤ extent-first ∧
    (s.step = 0 ∨ count-1 ≤ remaining/s.step.natAbs))

/-- Subtraction and division establish both mathematical endpoints,
    including a descending stream. No unsigned multiplication can wrap. -/
theorem division_guard (s : Span) (offset : s.offset.natAbs < UInt64.size)
    (size : extent < UInt64.size) (test : s.divided base count extent) : s.fits base count extent := by
  rcases test with empty | ⟨checked,first_,width,steps⟩
  · simp [fits,empty]
  have begin_ := (s.start_fits offset checked).2
  have room : (count-1) * s.step.natAbs ≤
      if s.step < 0 then s.first base else extent-s.first base-s.width := by
    apply product_le
    rcases steps with zero | fits_
    · left; simp [zero]
    · exact .inr fits_
  have distance : (((count-1)*s.step.natAbs : Nat) : Int) =
      (if s.step < 0 then - (s.step*(count-1 : Nat)) else s.step*(count-1 : Nat)) := by
    rw [Int.natCast_mul,Int.mul_comm]
    split
    · rw [show (s.step.natAbs : Int) = -s.step by omega,Int.neg_mul]
    · rw [show (s.step.natAbs : Int) = s.step by omega]
  have last : s.index base (count-1) = (s.first base : Int) + s.step*(count-1 : Nat) := by
    simp [index] at begin_ ⊢; omega
  unfold fits
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,begin_,last]
  right
  by_cases down : s.step < 0 <;> simp only [down,if_true,if_false] at room distance <;> omega

end Vive.Core.Loops.Span
