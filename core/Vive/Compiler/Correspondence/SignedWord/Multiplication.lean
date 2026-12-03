-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord.Representation

/-!
# The checked signed word multiplication guard

The low product is the modular encoding of the mathematical signed
product. The unsigned high product is corrected by subtracting the other
operand for each negative sign. The corrected word encodes the high
half of the signed product. The product fits a signed word precisely
when its high half is the sign extension of its low half.

`mul_fits` and `mul_value` relate the emitted word operations to the
range test and mathematical result, including the signed endpoints.
-/

namespace Vive.Compiler.Correspondence.SignedWord

open Core.IR

/-- The high word computed by the two sign-mask corrections. -/
def highProduct (x y : UInt64) : UInt64 :=
  Bin.mulHi.eval x y - (extension x &&& y) - (extension y &&& x)

private def correction (x y : UInt64) : Int := if integer x < 0 then y.toNat else 0

private theorem correct (x y : UInt64) : extension x &&& y = encode (correction x y) := by
  rw [extension_eq]
  unfold correction
  split <;> simp [UInt64.neg_one_and, UInt64.zero_and]
  rfl

private theorem sign_adjusted (x : UInt64) :
    integer x = (x.toNat : Int) - (if integer x < 0 then 2^64 else 0) := by
  simp only [negative]
  rw [integer_eq]
  split <;> split <;> omega

/-- Expand the two signed factors in the unsigned basis. -/
private theorem expand (x y : UInt64) :
    integer x * integer y = (x.toNat : Int) * y.toNat - correction x y * 2^64 - correction y x * 2^64 +
      (if integer x < 0 ∧ integer y < 0 then 2^128 else 0) := by
  have ax := sign_adjusted x
  have ay := sign_adjusted y
  unfold correction
  by_cases sx : integer x < 0 <;> by_cases sy : integer y < 0
  all_goals
    simp [sx, sy] at ax ay ⊢
    rw [ax, ay] <;> simp only [Int.sub_mul, Int.mul_sub] <;> omega

private theorem unsigned_high (x y : UInt64) :
    Bin.mulHi.eval x y = encode (((x.toNat : Int) * y.toNat) / 2^64) := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat]
  rfl

theorem highProduct_eq (x y : UInt64) :
    highProduct x y = encode (integer x * integer y / 2^64) := by
  rw [highProduct, unsigned_high, correct, correct, ← encode_sub, ← encode_sub]
  apply UInt64.toNat_inj.mp
  simp only [encode_nat]
  rw [expand]
  split <;> omega

theorem mul_encode (x y : UInt64) : x * y = encode (integer x * integer y) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, encode_nat, expand, ← Int.natCast_mul]
  split <;> omega

private theorem product_width (x y : UInt64) : (integer x * integer y).natAbs ≤ 2^126 := by
  have abs_bound (v : UInt64) : (integer v).natAbs ≤ 2^63 := by
    have h := fits_integer v
    unfold fits at h
    omega
  rw [Int.natAbs_mul]
  calc
    _ ≤ 2^63 * 2^63 := Nat.mul_le_mul (abs_bound x) (abs_bound y)
    _ = 2^126 := by rw [← Nat.pow_add]

private theorem fits_of_sign (n : Int) (bound : n.natAbs ≤ 2^126) :
    encode (n / 2^64) = extension (encode n) ↔ fits n := by
  rw [extension_eq]
  unfold fits
  simp only [negative, encode_nat]
  split
  · rw [← UInt64.toNat_inj, encode_nat]
    change ((n / 2^64) % 2^64).toNat = 2^64 - 1 ↔ _
    omega
  · rw [← UInt64.toNat_inj, encode_nat]
    change ((n / 2^64) % 2^64).toNat = 0 ↔ _
    omega

theorem mul_fits (x y : UInt64) : highProduct x y = extension (x * y) ↔ fits (integer x * integer y) := by
  rw [highProduct_eq, mul_encode]
  exact fits_of_sign _ (product_width x y)

theorem mul_value (x y : UInt64) (h : fits (integer x * integer y)) :
    integer (x * y) = integer x * integer y := by
  rw [mul_encode, integer_encode h]

theorem mul_guard (x y : UInt64) :
    Cmp.eq.eval (highProduct x y) (extension (Bin.mul.eval x y)) ↔ fits (integer x * integer y) := by
  simpa only [Cmp.eval, Bin.eval, beq_iff_eq] using mul_fits x y

end Vive.Compiler.Correspondence.SignedWord
