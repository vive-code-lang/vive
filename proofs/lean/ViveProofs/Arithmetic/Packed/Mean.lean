-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Two ways to compute an unsigned mean without overflowing the
    width of the operands. Shared and distinct bits account for the
    full sum before either rounding. -/
namespace ViveProofs.Arithmetic.Packed

private theorem next (f : Bool → Bool → Bool) (nz : a ≠ 0) (nonzero : b ≠ 0) :
    Nat.bitwise f a b = 2 * Nat.bitwise f (a/2) (b/2) +
      (if f (decide (a%2 = 1)) (decide (b%2 = 1)) then 1 else 0) := by
  rw [Nat.bitwise]
  simp only [nz,nonzero,if_false]
  split <;> omega

theorem decompose (a b : Nat) :
    a+b = 2*(a &&& b) + (a ^^^ b) ∧ (a ||| b) = (a &&& b) + (a ^^^ b) := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    by_cases az : a = 0
    · simp [az]
    by_cases bz : b = 0
    · simp [bz]
    have above := ih (Nat.pos_of_ne_zero az) (b/2)
    change _ = 2 * Nat.bitwise and _ _ + Nat.bitwise bne _ _ ∧
      Nat.bitwise or _ _ = Nat.bitwise and _ _ + Nat.bitwise bne _ _ at above ⊢
    simp only [next _ az bz]
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;>
      simp [ha,hb] <;> omega

theorem mean_floor (a b : Nat) : (a &&& b) + (a ^^^ b) / 2 = (a+b)/2 := by
  have := decompose a b
  omega

theorem mean_ceil (a b : Nat) : (a ||| b) - (a ^^^ b) / 2 = (a+b+1)/2 := by
  have := decompose a b
  omega

end ViveProofs.Arithmetic.Packed
