-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Encoding

namespace Vive.IEEE

theorem logRatio_one {n : Nat} (nonzero : n ≠ 0) : logRatio n 1 = (n.log2 : Int) := by
  have one : Nat.log2 1 = 0 := @Nat.log2_two_pow 0
  simp [logRatio, one, Nat.shiftLeft_eq, Nat.log2_self_le nonzero]

/-- Rounding a scaled integer can carry into the next binade. -/
theorem nearestEven_integer_bound {n bits : Nat} {shift : Int}
    (limit : shift + (n.log2 : Int) ≤ bits) : nearestEven n 1 shift ≤ 2^(bits+1) := by
  have powers : n.log2 + 1 + shift.toNat ≤ bits + 1 + (-shift).toNat := by omega
  have smaller := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos shift.toNat)
  rw [← Nat.pow_add] at smaller
  have top := Nat.lt_of_lt_of_le smaller (Nat.pow_le_pow_right (by decide : 0 < 2) powers)
  rw [Nat.pow_add] at top
  have q := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (-shift).toNat)).2 top
  simp only [nearestEven, Nat.shiftLeft_eq, Nat.one_mul]
  split <;> omega

end Vive.IEEE
