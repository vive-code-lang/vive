-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord.Representation

/-!
# Signed word shifts and their checked guards

The count comparison accepts exactly the signed integers from 0 to
63. The forward shift encodes multiplication by the corresponding
power of two. Shifting that word back with sign extension recovers
the original operand exactly when the mathematical product fits in
the signed word interval. The reverse shift always gives the floor
quotient at a valid count.
-/

namespace Vive.Compiler.Correspondence.SignedWord

open Core.IR

theorem count_valid (c : UInt64) : c < 64 ↔ 0 ≤ integer c ∧ integer c < 64 := by
  have := c.toNat_lt
  change c.toNat < 64 ↔ _
  rw [integer_eq]
  split <;> omega

theorem count_nat (c : UInt64) (valid : c < 64) : (integer c).toNat = c.toNat := by
  have h : c.toNat < 64 := valid
  rw [integer_eq, if_pos (show c.toNat < 2^63 by omega)]
  rfl

theorem count_guard (c : UInt64) : Cmp.lt.eval c 64 ↔ 0 ≤ integer c ∧ integer c < 64 := by
  simpa only [Cmp.eval, decide_eq_true_eq] using count_valid c

private theorem positive (k : Nat) : 0 < (2 : Int)^k := Int.pow_pos (by decide)

theorem shift_right_fits (h : fits n) (k : Nat) : fits (n / 2^k) := by
  have pos := positive k
  unfold fits at *
  rw [Int.le_ediv_iff_mul_le pos, Int.ediv_lt_iff_lt_mul pos]
  omega

theorem ashr_integer (x c : UInt64) :
    integer ((Bin.ashr .u64).eval x c) = integer x / 2^(c.toNat % 64) := by
  rw [ashr_value, integer_encode (shift_right_fits (fits_integer x) _)]

private theorem shifted (x : UInt64) (k : Nat) :
    (x.toNat * 2^k) % 2^64 = (integer x * 2^k % 2^64).toNat := by
  have eq : (↑(x.toNat * 2^k : Nat) : Int) = (x.toNat : Int) * 2^k := by
    rw [Int.natCast_mul, Int.natCast_pow]
    rfl
  rw [integer_eq]
  split
  · rw [← eq]
    rfl
  · rw [Int.sub_mul, ← eq]
    omega

theorem shl_encode (x c : UInt64) : Bin.shl.eval x c = encode (integer x * 2^(c.toNat % 64)) := by
  apply UInt64.toNat_inj.mp
  rw [Bin.eval, UInt64.toNat_shiftLeft, UInt64.toNat_mod, Nat.shiftLeft_eq, encode_nat]
  change x.toNat * 2^(c.toNat % 64 % 64) % 2^64 = _
  rw [Nat.mod_mod]
  exact shifted ..

/-- The signed minimum is a multiple of every permitted power of two.
    Rounding a word down to such a multiple stays inside the interval. -/
private theorem rounded_down (h : fits n) (k : Nat) (lim : k < 64) : fits (n / 2^k * 2^k) := by
  have factor : (2 : Nat)^(63-k) * 2^k = 2^63 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have same : (2 : Int)^(63-k) * 2^k = 2^63 := by
    simpa only [Int.natCast_mul, Int.natCast_pow] using congrArg (fun z : Nat => (z : Int)) factor
  have neg : -((2 : Int)^(63-k)) * 2^k = -(2^63) := by rw [Int.neg_mul, same]
  have pos := positive k
  have low : -((2 : Int)^(63-k)) ≤ n / 2^k := by
    rw [Int.le_ediv_iff_mul_le pos, neg]
    exact h.1
  have high : n / 2^k < (2 : Int)^(63-k) := by
    rw [Int.ediv_lt_iff_lt_mul pos, same]
    exact h.2
  have a := Int.mul_le_mul_of_nonneg_right low (Int.le_of_lt pos)
  have b := Int.mul_lt_mul_of_pos_right high pos
  rw [neg] at a
  rw [same] at b
  exact ⟨a, b⟩

/-- The inverse-shift guard for the masked count used by the word instructions. -/
theorem shl_fits (x c : UInt64) :
    (Bin.ashr .u64).eval (Bin.shl.eval x c) c = x ↔ fits (integer x * 2^(c.toNat % 64)) := by
  constructor
  · intro inv
    have val := congrArg integer inv
    rw [ashr_integer] at val
    rw [← val]
    exact rounded_down (fits_integer _) _ (Nat.mod_lt _ (by decide))
  · intro valid
    rw [ashr_value, shl_encode, integer_encode valid, Int.mul_ediv_cancel _ (Int.ne_of_gt (positive _)),
      encode_integer]

theorem shl_value (x c : UInt64) (count : c < 64) (valid : fits (integer x * 2^c.toNat)) :
    integer (Bin.shl.eval x c) = integer x * 2^c.toNat := by
  have lt : c.toNat < 64 := count
  rw [shl_encode, Nat.mod_eq_of_lt lt, integer_encode valid]

theorem shr_value (x c : UInt64) (count : c < 64) :
    integer ((Bin.ashr .u64).eval x c) = integer x / 2^c.toNat := by
  have lt : c.toNat < 64 := count
  rw [ashr_integer, Nat.mod_eq_of_lt lt]

/-- The combined count and inverse-shift tests emitted for a checked left shift. -/
theorem shl_guard (x c : UInt64) :
    (Cmp.lt.eval c 64 && Cmp.eq.eval ((Bin.ashr .u64).eval (Bin.shl.eval x c) c) x) ↔
      0 ≤ integer c ∧ integer c < 64 ∧ fits (integer x * 2^c.toNat) := by
  simp only [Bool.and_eq_true, Cmp.eval, decide_eq_true_eq, beq_iff_eq, shl_fits]
  rw [← and_assoc, ← count_valid]
  by_cases valid : c < 64
  · have lt : c.toNat < 64 := valid
    rw [Nat.mod_eq_of_lt lt]
  · simp [valid]

end Vive.Compiler.Correspondence.SignedWord
