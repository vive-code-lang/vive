-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord
import Vive.Core.IR.Word.ShiftProof

/-! Two's complement encodes integers modulo the size of the word.
    Values in the signed interval decode exactly. Arithmetic right
    shift divides the signed value with rounding toward negative infinity. -/
namespace Vive.Compiler.Correspondence.SignedWord
open Core.IR

def encode (n : Int) : UInt64 := (n % 2^64).toNat.toUInt64

theorem encode_nat (n : Int) : (encode n).toNat = (n % 2^64).toNat := by
  change (n % 2^64).toNat % 2^64 = _
  omega

theorem integer_eq (x : UInt64) :
    integer x = if x.toNat < 2^63 then (x.toNat : Int) else (x.toNat : Int) - 2^64 := by
  rw [integer,BitVec.toInt_eq_toNat_cond]
  change (if 2*x.toNat < 2^64 then (x.toNat : Int) else (x.toNat : Int)-2^64) = _
  split <;> split <;> omega

theorem negative (x : UInt64) : integer x < 0 ↔ 2^63 ≤ x.toNat := by
  have := x.toNat_lt
  rw [integer_eq]; split <;> omega

theorem fits_integer (x : UInt64) : fits (integer x) := by
  have := x.toNat_lt
  unfold fits; rw [integer_eq]; split <;> omega

@[simp] theorem encode_integer (x : UInt64) : encode (integer x) = x := by
  have := x.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [encode_nat,integer_eq]; split <;> omega

theorem integer_encode (valid : fits n) : integer (encode n) = n := by
  unfold fits at valid
  rw [integer_eq,encode_nat]
  split <;> omega

theorem encode_add (x y : Int) : encode (x+y) = encode x + encode y := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add,encode_nat]
  omega

theorem encode_sub (x y : Int) : encode (x-y) = encode x - encode y := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_sub,encode_nat]
  omega

@[simp] theorem encode_word (x : UInt64) : encode (x.toNat : Int) = x := by
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt
  rw [encode_nat]
  omega

theorem encode_neg (x : Int) : encode (-x) = -encode x := by
  rw [←Int.zero_sub,encode_sub]; rfl

theorem ashr_value (x c : UInt64) : (Bin.ashr .u64).eval x c = encode (integer x / 2^(c.toNat%64)) := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat,← UInt64.toNat_toBitVec,Bin.eval,WordWidth.signedShift_bits]
  simp [integer,WordWidth.bits,Int.shiftRight_eq_div_pow,Int.natCast_pow]

def extension (x : UInt64) := (Bin.ashr .u64).eval x 63

theorem extension_eq (x : UInt64) : extension x = if integer x < 0 then -1 else 0 := by
  have v := fits_integer x
  unfold fits at v
  have top : integer x / 2^63 = if integer x < 0 then -1 else 0 := by split <;> omega
  rw [extension,ashr_value]
  change encode (integer x / 2^63) = _
  rw [top]
  split <;> rfl

end Vive.Compiler.Correspondence.SignedWord
