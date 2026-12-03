-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init.Data.BitVec.Bitblast
import Init.Data.UInt.Bitwise

/-! The sign bit changes the unsigned comparison into a signed one.
The xor and mask tests emitted for addition and subtraction inspect
that bit for exactly the overflows of two's complement arithmetic. -/
namespace Vive.Compiler.Correspondence.SignedWord

def sign : UInt64 := UInt64.ofNat (2^63)
def integer (x : UInt64) := x.toBitVec.toInt
def bias (x : UInt64) := x ^^^ sign

theorem bias_value (x : UInt64) : ((bias x).toNat : Int) = integer x + 2^63 := by
  have limit := UInt64.toNat_lt x
  have high := Nat.xor_div_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  have low := Nat.xor_mod_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  simp only [Nat.mod_self, Nat.xor_zero] at low
  simp only [bias, UInt64.toNat_xor, sign, integer, BitVec.toInt_eq_toNat_cond]
  change ((x.toNat ^^^ (2^63 : Nat) : Nat) : Int) =
    (if 2 * x.toNat < 2^64 then (x.toNat : Int) else (x.toNat : Int) - 2^64) + 2^63
  by_cases small : x.toNat < 2^63
  · rw [show x.toNat / 2^63 = 0 by omega] at high
    simp only [Nat.zero_xor] at high
    split <;> omega
  · rw [show x.toNat / 2^63 = 1 by omega] at high
    have top : (x.toNat ^^^ (2^63 : Nat)) / 2^63 = 0 := high
    split <;> omega

theorem bias_le (x y : UInt64) : bias x ≤ bias y ↔ integer x ≤ integer y := by
  rw [UInt64.le_iff_toNat_le]
  have := bias_value x
  have := bias_value y
  omega

theorem bias_lt (x y : UInt64) : bias x < bias y ↔ integer x < integer y := by
  rw [UInt64.lt_iff_toNat_lt]
  have := bias_value x
  have := bias_value y
  omega

def fits (z : Int) := -(2^63) ≤ z ∧ z < 2^63

instance (z : Int) : Decidable (fits z) := by unfold fits; infer_instance

theorem add_value (x y : UInt64) (valid : fits (integer x + integer y)) :
    integer (x+y) = integer x + integer y := by
  unfold fits integer at valid
  simp only [integer, UInt64.toBitVec_add, BitVec.toInt_add, Int.bmod]
  omega

theorem sub_value (x y : UInt64) (valid : fits (integer x - integer y)) :
    integer (x-y) = integer x - integer y := by
  unfold fits integer at valid
  simp only [integer, UInt64.toBitVec_sub, BitVec.toInt_sub, Int.bmod]
  omega

def bound (n : Int) : UInt64 := (n + 2^63).toNat.toUInt64

theorem bound_value {n : Int} (valid : fits n) : ((bound n).toNat : Int) = n + 2^63 := by
  unfold fits at valid
  change (((n + 2^63).toNat % 2^64 : Nat) : Int) = n + 2^63
  omega

theorem in_range (w : UInt64) (lo : fits lower) (hi : fits upper) :
    (bound lower ≤ bias w ∧ bias w ≤ bound upper) ↔ (lower ≤ integer w ∧ integer w ≤ upper) := by
  simp only [UInt64.le_iff_toNat_le]
  have := bound_value lo
  have := bound_value hi
  have := bias_value w
  omega

private theorem belowSign (x : UInt64) : x < sign ↔ x.toBitVec.msb = false := by
  rw [UInt64.lt_iff_toNat_lt, BitVec.msb_eq_decide]
  change x.toNat < 2^63 ↔ decide (2^63 ≤ x.toNat) = false
  simp

theorem add_fits (x y : UInt64) :
    ((x ^^^ (x+y)) &&& (y ^^^ (x+y))) < sign ↔ fits (integer x + integer y) := by
  have eq : ((x ^^^ (x+y)) &&& (y ^^^ (x+y))).toBitVec.msb =
      BitVec.saddOverflow x.toBitVec y.toBitVec := by
    rw [BitVec.saddOverflow_eq]
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, UInt64.toBitVec_add, BitVec.msb_and, BitVec.msb_xor]
    cases x.toBitVec.msb <;> cases y.toBitVec.msb <;> cases (x.toBitVec+y.toBitVec).msb <;> rfl
  rw [belowSign, eq]
  simp [BitVec.saddOverflow, fits, integer, and_comm]

theorem sub_fits (x y : UInt64) :
    ((x ^^^ y) &&& (x ^^^ (x-y))) < sign ↔ fits (integer x - integer y) := by
  have eq : ((x ^^^ y) &&& (x ^^^ (x-y))).toBitVec.msb =
      BitVec.ssubOverflow x.toBitVec y.toBitVec := by
    rw [BitVec.ssubOverflow_eq]
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, UInt64.toBitVec_sub, BitVec.msb_and, BitVec.msb_xor]
    cases x.toBitVec.msb <;> cases y.toBitVec.msb <;> cases (x.toBitVec-y.toBitVec).msb <;> rfl
  rw [belowSign, eq]
  simp [BitVec.ssubOverflow, fits, integer, and_comm]

end Vive.Compiler.Correspondence.SignedWord
