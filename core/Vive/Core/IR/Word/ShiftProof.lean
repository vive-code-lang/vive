-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.IR

private theorem amount (w : WordWidth) (k : UInt64) :
    ((k % w.bits.toUInt64).toInt64.toBitVec.smod 64).toNat = k.toNat % w.bits := by
  let x := (k % w.bits.toUInt64).toInt64.toBitVec
  change (x.smod 64).toNat = _
  have eq : x.toNat = k.toNat % w.bits := by
    cases w <;> simp [x,WordWidth.bits]
  have lt : x.toNat < 64 := by
    rw [eq]; cases w <;> simp [WordWidth.bits] <;> omega
  have pos : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  simp [BitVec.toNat_smod,pos,show (64#64).msb = false by decide,Nat.mod_eq_of_lt lt,← eq]

/-- The casts preserve the signed low field. Division by a power of
    two rounds toward negative infinity even for a negative operand. -/
theorem WordWidth.signedShift_bits (w : WordWidth) (x k : UInt64) :
    (w.signedShift x k).toBitVec = BitVec.ofInt 64 ((x.toBitVec.setWidth w.bits).toInt >>> (k.toNat%w.bits)) := by
  simp only [WordWidth.signedShift,Int64.toBitVec_toUInt64,Int64.toBitVec_shiftRight,BitVec.sshiftRight',
    BitVec.sshiftRight_eq,amount]
  cases w <;> simp [WordWidth.bits,BitVec.toInt_signExtend_of_le]

private theorem fieldBits (x : BitVec 64) (w k : Nat) (large : w ≤ 64) (fit : k < w) :
    ((x <<< k).setWidth w).sshiftRight k = (x.setWidth (w-k)).signExtend w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight,BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft]
  by_cases h : k+i < w <;>
    simp (disch := omega) only [if_pos,if_neg,decide_eq_true,decide_eq_false,Bool.not_false,
      Bool.true_and,show k+i-k = i by omega,show w-1-k = w-k-1 by omega]

/-- Shifting a low field up to the sign bit and back sign-extends it. -/
theorem WordWidth.signedShift_field (w : WordWidth) (x : UInt64) (k : Nat) (fit : k < w.bits) :
    (w.signedShift (x <<< k.toUInt64) k.toUInt64).toBitVec =
      (x.toBitVec.setWidth (w.bits-k)).signExtend 64 := by
  have size : w.bits ≤ 64 := by cases w <;> decide
  have count : k.toUInt64.toNat = k := by
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have lft : (x <<< k.toUInt64).toBitVec = x.toBitVec <<< k := by
    rw [UInt64.toBitVec_shiftLeft]
    change x.toBitVec <<< ((k.toUInt64.toBitVec % 64).toNat) = _
    simp [count,Nat.mod_eq_of_lt (show k < 64 by omega)]
  rw [WordWidth.signedShift_bits,lft,count,Nat.mod_eq_of_lt fit,←BitVec.toInt_sshiftRight,
    fieldBits x.toBitVec w.bits k size fit,BitVec.toInt_signExtend_of_le (by omega)]
  rfl

end Vive.Core.IR
