-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Packed.Evaluation
import ViveProofs.Arithmetic.Representation
import Vive.Core.IR.Word.ShiftProof

/-!
# VC-001 · Word arithmetic

A word represents an unsigned integer modulo 2^64. A narrow signed
right shift first interprets the low bits as a signed integer and
extends its sign into the result word. Packed operations use their
field rules at the chosen width.
-/

namespace ViveProofs.Arithmetic.Word
open Vive.Core Vive.Core.IR

/-- Mathematical result of a binary operation on two unsigned words. -/
def meaning (op : Bin) (a b : Nat) : Nat :=
  match op with
  | .add => (a + b) % 2 ^ 64
  | .sub => ((Int.ofNat a - Int.ofNat b) % 2 ^ 64).toNat
  | .mul => a * b % 2 ^ 64
  | .band => a &&& b
  | .bor => a ||| b
  | .xor => a ^^^ b
  | .shl => a * 2 ^ (b % 64) % 2 ^ 64
  | .shr => a / 2 ^ (b % 64)
  | .mulHi => a * b / 2 ^ 64
  | .order => if a < b then 0 else if a = b then 1 else 2
  | .ashr width =>
    let signed := represent ⟨true, width⟩ a
    (signed / 2 ^ (b % width.bits) % 2 ^ 64).toNat
  | .lanes fn width => Packed.meaning fn width a b

private theorem high_fits (a b : UInt64) : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b.toNat_lt))
    (Nat.mul_lt_mul_of_pos_right a.toNat_lt (Nat.two_pow_pos _))

private theorem signed_input (w : WordWidth) (a : UInt64) :
    (a.toBitVec.setWidth w.bits).toInt = represent ⟨true, w⟩ a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,UInt64.toNat_toBitVec]
  have bound := a.toNat_lt
  cases w <;> simp [WordWidth.bits, represent, IntRep.bits] <;> omega

/-- The complete binary instruction set agrees with its mathematical
    semantics for every pair of input words. -/
theorem eval_eq (op : Bin) (a b : UInt64) :
    (op.eval a b).toNat = meaning op a.toNat b.toNat := by
  cases op <;>
    simp [Bin.eval, meaning, Packed.eval_eq, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (high_fits a b)]
  case sub =>
    have := b.toNat_lt
    rw [UInt64.toNat_sub]
    omega
  case order =>
    simp only [UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
    split <;> first | rfl | split <;> rfl
  case ashr w =>
    rw [←UInt64.toNat_toBitVec,WordWidth.signedShift_bits,BitVec.toNat_ofInt,
      signed_input,Int.shiftRight_eq_div_pow,Int.natCast_pow]
    rfl

end ViveProofs.Arithmetic.Word
