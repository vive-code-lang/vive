-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Packing

/-!
# Decimal orders and exact rational bounds

A nonzero coefficient has a positive number of significant digits.
Its value multiplied by 10 raised to a signed shift has a decimal
order determined by that shift and the significant digit count.
Moving negative powers into the denominator gives an exact ratio.
The preset decimal thresholds lie outside both formats' rounding
endpoints. `small` and `large` are inequalities on the ratio itself,
including shifts beyond the range of machine integers.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

open Vive.IEEE (Precision Raw zero infinity nearestEven pack ofDecimal)

variable {p : Precision} {n d : Nat}

def numerator (n : Nat) (e : Int) := n*10^e.toNat
def divisor (e : Int) := 10^(-e).toNat
def order (width : Nat) (e : Int) := e + (width : Int) - 1

def lower : Precision → Nat | .binary32 => 46 | .binary64 => 324
def upper : Precision → Nat | .binary32 => 38 | .binary64 => 308
def bottom (p : Precision) := p.bias.toNat + p.fractionBits
def top (p : Precision) := p.bias.toNat + 1

structure Span (width n : Nat) : Prop where
  pos : 0 < width
  low : 10^(width-1) ≤ n
  high : n < 10^width

theorem Span.positive (s : Span w n) : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) s.low

theorem divisor_pos (s : Int) : 0 < divisor s := Nat.pow_pos (by decide)

theorem numerator_pos (h : 0 < n) (s : Int) : 0 < numerator n s := Nat.mul_pos h (Nat.pow_pos (by decide))

theorem smaller {k : Nat} (width : Span w n) (ord : order w s < -(k : Int)) : numerator n s * 10^k < divisor s := by
  have rel : w + s.toNat + k ≤ (-s).toNat := by unfold order at ord; omega
  unfold numerator divisor
  calc
    n * 10^s.toNat * 10^k < 10^w * 10^s.toNat * 10^k :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right width.high (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    _ = 10^(w+s.toNat+k) := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ 10^(-s).toNat := Nat.pow_le_pow_right (by decide) rel

theorem greater {k : Nat} (width : Span w n) (ord : (k : Int) < order w s) : divisor s * 10^(k+1) ≤ numerator n s := by
  have pos := width.pos
  have rel : (-s).toNat + (k+1) ≤ w-1+s.toNat := by unfold order at ord; omega
  unfold numerator divisor
  rw [← Nat.pow_add]
  calc
    10^((-s).toNat + (k+1)) ≤ 10^(w-1+s.toNat) := Nat.pow_le_pow_right (by decide) rel
    _ = 10^(w-1) * 10^s.toNat := Nat.pow_add ..
    _ ≤ n*10^s.toNat := Nat.mul_le_mul_right _ width.low

theorem tiny_bound (p : Precision) : 2^bottom p ≤ 10^lower p := by cases p <;> decide +kernel
theorem huge_bound (p : Precision) : 2^top p ≤ 10^(upper p+1) := by cases p <;> decide +kernel

/-- Below the half-minimum subnormal. -/
theorem small (width : Span w n) (ord : order w s < -(lower p : Int)) :
    numerator n s * 2^bottom p < divisor s :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (tiny_bound p)) (smaller width ord)

/-- At or beyond the first overflowing binary binade. -/
theorem large (width : Span w n) (ord : (upper p : Int) < order w s) :
    divisor s * 2^top p ≤ numerator n s :=
  Nat.le_trans (Nat.mul_le_mul_left _ (huge_bound p)) (greater width ord)

end ViveProofs.Arithmetic.Floating.Decimal
