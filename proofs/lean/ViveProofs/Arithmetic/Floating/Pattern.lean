-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Encoding

/-!
# Ordered magnitude tests in a binary floating encoding

A magnitude consists of the exponent times the fraction unit plus
the fraction. Its order is lexicographic in these two fields, so
tests on a binade boundary reduce to exponent comparisons. This
also gives the exact integer magnitude extracted by a mask after
the unused carrier bits are discarded.
-/

namespace ViveProofs.Arithmetic.Floating

open Vive.IEEE (Precision Raw)

variable {p : Precision} {v : Fields} {k : Nat}

def magnitude (p : Precision) (v : Fields) := v.exponent * p.unit + v.fraction

def input (p : Precision) (w : UInt64) : Raw p := BitVec.ofNat p.width w.toNat

theorem head_div (ok : Valid p v) : magnitude p v / p.unit = v.exponent := by
  have pos : 0 < p.unit := Nat.two_pow_pos _
  unfold magnitude
  rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt ok.2, Nat.add_zero]

theorem head_lt (ok : Valid p v) : magnitude p v < k*p.unit ↔ v.exponent < k := by
  rw [← Nat.div_lt_iff_lt_mul (show 0 < p.unit from Nat.two_pow_pos _), head_div ok]

theorem head_le (ok : Valid p v) :
    magnitude p v ≤ k*p.unit ↔ v.exponent < k ∨ v.exponent = k ∧ v.fraction = 0 := by
  have low := head_lt (k := k) ok
  have pos : 0 < p.unit := Nat.two_pow_pos _
  rcases Nat.lt_trichotomy v.exponent k with h|rfl|h
  · omega
  · unfold magnitude
    omega
  · have := Nat.mul_lt_mul_of_pos_right h pos
    unfold magnitude
    omega

theorem magnitude_nan (ok : Valid p v) : p.special * p.unit < magnitude p v ↔ v.exponent = p.special ∧ v.fraction ≠ 0 := by
  have h := head_le (k := p.special) ok
  have := ok.1
  omega

theorem input_magnitude (p : Precision) (w : UInt64) :
    magnitude p (unpack p (input p w)) = w.toNat % 2^(p.width-1) := by
  cases p with
  | binary32 =>
    change w.toNat%2^32 / 2^23 % 256 * 2^23 + w.toNat%2^32 % 2^23 = w.toNat % 2^31
    omega
  | binary64 =>
    change w.toNat%2^64 / 2^52 % 2048 * 2^52 + w.toNat%2^64 % 2^52 = w.toNat % 2^63
    omega

theorem input_sign (p : Precision) (w : UInt64) :
    (unpack p (input p w)).negative = (w.toNat / 2^(p.width-1) % 2 == 1) := by
  apply congrArg (· == 1)
  change (w.toNat % 2^p.width) / 2^(p.width-1) = w.toNat / 2^(p.width-1) % 2
  have h := w.toNat_lt
  cases p <;> simp [Precision.width, Precision.exponentBits, Precision.fractionBits] <;> omega

end ViveProofs.Arithmetic.Floating
