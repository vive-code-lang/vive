-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Encoding

/-!
# Binary64 ceiling and truncation into the unsigned word range

`Unsigned.result` interprets a finite signed significand at its
binary scale as an exact integer ratio. Values in (-1,0] produce
zero. A positive input below 2⁶⁴ produces its floor or ceiling.
The remaining values, infinities and NaNs refuse. The two quotient
lemmas characterize floor as the largest integer below the exact
value and ceiling as the smallest integer above it.

For each valid binary64 encoding, `decode_field` reduces this
specification to comparisons against biased exponents 1023, 1075
and 1087. The last admitted binade has an integral significand
shifted by at most 11 bits. `result_bound` ensures that even the
ceiling of an admitted value fits in the unsigned destination.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

namespace Unsigned

/-- Floor or ceiling of a nonnegative rational with positive denominator. -/
def quotient (up : Bool) (n d : Nat) := if up && n != 0 then (n - 1) / d + 1 else n / d

theorem floor_ge (positive : 0 < d) : k ≤ quotient false n d ↔ k * d ≤ n :=
  Nat.le_div_iff_mul_le positive

theorem ceil_le (positive : 0 < d) : quotient true n d ≤ k ↔ n ≤ k * d := by
  unfold quotient
  by_cases zero : n = 0
  · simp [zero]
  · have lt : (n - 1) / d < k ↔ n - 1 < k * d := Nat.div_lt_iff_lt_mul positive
    simp only [Bool.true_and, bne_iff_ne, if_pos zero]
    omega

/-- A negative value in (-1,0] returns zero. A nonnegative value
    below 2⁶⁴ returns its floor or ceiling. The remaining inputs
    refuse, including both infinities and all NaNs. -/
def result (up : Bool) : Number → Option Nat
  | .finite negative m e =>
    let n := m * 2 ^ e.toNat
    let d := 2 ^ (-e).toNat
    if negative then if n < d then some 0 else none
    else if n < 2 ^ 64 * d then some (quotient up n d) else none
  | _ => none

def offset (up : Bool) : Nat := if up then 1 else 0

theorem quotient_small (small : n < d) (present : 0 < n) : quotient up n d = offset up := by
  have q := Nat.div_eq_of_lt small
  have before := Nat.div_eq_of_lt (show n - 1 < d by omega)
  cases up <;> simp [quotient, offset, show n ≠ 0 by omega, q, before]

theorem quotient_formula (present : 0 < n) : quotient up n d = (n-offset up) / d + offset up := by
  cases up <;> simp [quotient, offset, show n ≠ 0 by omega]

theorem quotient_integral (up : Bool) (n : Nat) : quotient up n 1 = n := by
  by_cases zero : n = 0
  · simp [quotient, zero]
  · cases up <;> simp [quotient, zero]; omega

abbrev mag (v : Fields) := significand .binary64 v
abbrev exp (v : Fields) := scale .binary64 v
abbrev num (v : Fields) := mag v * 2 ^ (exp v).toNat
abbrev den (v : Fields) := 2 ^ (-exp v).toNat

variable {v : Fields}

theorem exp_eq (v : Fields) : exp v = (max 1 v.exponent : Nat) - (1075 : Int) := by
  change (↑(max 1 v.exponent) : Int) - 1023 - 52 = _
  omega

theorem mag_eq (v : Fields) : mag v = (if v.exponent = 0 then 0 else 2^52) + v.fraction := rfl

theorem mag_low (nonzero : v.exponent ≠ 0) : 2^52 ≤ mag v := by simp [mag_eq, nonzero]

theorem mag_limit (h : Valid .binary64 v) : mag v < 2^53 := by
  have frac : v.fraction < 2^52 := h.2
  rw [mag_eq]
  split <;> omega

theorem num_zero : num v = 0 ↔ v.exponent = 0 ∧ v.fraction = 0 := by
  unfold num
  rw [mag_eq]
  split <;> simp_all [Nat.mul_eq_zero, Nat.ne_of_gt (Nat.two_pow_pos (exp v).toNat)]

theorem num_low (h : v.exponent < 1075) : num v = mag v := by
  have e := exp_eq v
  have zero : (exp v).toNat = 0 := by omega
  simp [num, zero]

theorem den_high (h : 1075 ≤ v.exponent) : den v = 1 := by
  have e := exp_eq v
  have zero : (-exp v).toNat = 0 := by omega
  simp [den, zero]

theorem num_high (h : 1075 ≤ v.exponent) : num v = mag v * 2^(v.exponent - 1075) := by
  have e := exp_eq v
  have k : (exp v).toNat = v.exponent - 1075 := by omega
  rw [num, k]

theorem den_normal (h : v.exponent ≠ 0) : den v = 2^(1075 - v.exponent) := by
  have e := exp_eq v
  have k : (-exp v).toNat = 1075 - v.exponent := by omega
  rw [den, k]

theorem below_one (valid : Valid .binary64 v) : num v < den v ↔ v.exponent < 1023 := by
  have e := exp_eq v
  by_cases low : v.exponent < 1023
  · have tiny : 53 ≤ (-exp v).toNat := by omega
    have upper : 2^53 ≤ den v := Nat.pow_le_pow_right (by decide) tiny
    rw [num_low (by omega)]
    exact iff_of_true (Nat.lt_of_lt_of_le (mag_limit valid) upper) low
  · have tiny : (-exp v).toNat ≤ 52 := by omega
    have upper : den v ≤ 2^52 := Nat.pow_le_pow_right (by decide) tiny
    have lower : 2^52 ≤ mag v := mag_low (by omega)
    have scale : mag v ≤ num v := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact iff_of_false (by omega) low

theorem below_word (valid : Valid .binary64 v) : num v < 2^64 * den v ↔ v.exponent < 1087 := by
  have size := mag_limit valid
  by_cases low : v.exponent < 1075
  · rw [num_low low]
    have pos : 0 < den v := Nat.two_pow_pos _
    omega
  have high : 1075 ≤ v.exponent := by omega
  rw [den_high high, Nat.mul_one, num_high high]
  by_cases fits : v.exponent < 1087
  · have small : 2^(v.exponent - 1075) ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
    have top := Nat.mul_le_mul_left (mag v) small
    omega
  · have high : 2^12 ≤ 2^(v.exponent - 1075) := Nat.pow_le_pow_right (by decide) (by omega)
    have min := mag_low (v := v) (by omega)
    have := Nat.mul_le_mul min high
    omega

def whole (v : Fields) := mag v * 2^(v.exponent - 1075)

def fraction (up : Bool) (v : Fields) := (mag v - offset up) / 2^(1075 - v.exponent) + offset up

def byExponent (up : Bool) (v : Fields) : Option Nat :=
  if v.negative then if v.exponent < 1023 then some 0 else none
  else if v.exponent < 1087 then
    if v.exponent < 1023 then some (if v.exponent = 0 ∧ v.fraction = 0 then 0 else offset up)
    else if 1075 ≤ v.exponent then some (whole v) else some (fraction up v)
  else none

theorem fields (valid : Valid .binary64 v) : result up (value .binary64 v) = byExponent up v := by
  unfold value
  by_cases finite : v.exponent < Precision.binary64.special
  · rw [if_pos finite]
    change (if v.negative then if num v < den v then some 0 else none
      else if num v < 2^64 * den v then some (quotient up (num v) (den v)) else none) = _
    simp only [byExponent, below_one valid, below_word valid]
    by_cases neg : v.negative <;> simp only [neg, Bool.false_eq_true, ↓reduceIte]
    by_cases upper : v.exponent < 1087 <;> simp only [upper, ↓reduceIte]
    by_cases tiny : v.exponent < 1023
    · rw [if_pos tiny]
      by_cases z : num v = 0
      · rw [if_pos (num_zero.mp z), z]
        simp [quotient]
      · rw [if_neg (mt num_zero.mpr z), quotient_small ((below_one valid).mpr tiny) (by omega)]
    · rw [if_neg tiny]
      by_cases large : 1075 ≤ v.exponent
      · rw [if_pos large, den_high large, quotient_integral, num_high large]
        rfl
      · rw [if_neg large, num_low (by omega), den_normal (by omega), quotient_formula]
        · rfl
        · have := mag_low (v := v) (by omega)
          omega
  · rw [if_neg finite]
    change ¬v.exponent < 2047 at finite
    have low : ¬v.exponent < 1023 := by omega
    have high : ¬v.exponent < 1087 := by omega
    split <;> simp [result, byExponent, low, high]

theorem decode_field (raw : Raw .binary64) :
    result up (decode .binary64 raw) = byExponent up (unpack .binary64 raw) := by
  rw [decode_eq, fields (unpack_valid ..)]

theorem domain (raw : Raw .binary64) : (result up (decode .binary64 raw)).isSome ↔
    (unpack .binary64 raw).exponent < (if (unpack .binary64 raw).negative then 1023 else 1087) := by
  rw [decode_field]
  unfold byExponent
  split <;> (repeat' split) <;> simp_all

theorem whole_bound (valid : Valid .binary64 v) (low : 1075 ≤ v.exponent) (high : v.exponent < 1087) :
    whole v < 2^64 := by
  have top := (below_word valid).mpr high
  rwa [den_high low, Nat.mul_one, num_high low] at top

theorem offset_le (up : Bool) : offset up ≤ 1 := by cases up <;> decide

theorem fraction_bound (valid : Valid .binary64 v) (normal : v.exponent ≠ 0) : fraction up v < 2^53 := by
  have one := offset_le up
  have lo := mag_low normal
  have limit := mag_limit valid
  have le := Nat.div_le_self (mag v - offset up) (2^(1075-v.exponent))
  unfold fraction
  omega

private theorem quotient_scale (up : Bool) (n d c : Nat) (hd : 0 < d) (hc : 0 < c) :
    quotient up (n * c) (d * c) = quotient up n d := by
  cases up
  · exact Nat.mul_div_mul_right n d hc
  · have eq (k : Nat) : quotient true (n * c) (d * c) ≤ k ↔ quotient true n d ≤ k := by
      rw [ceil_le (Nat.mul_pos hd hc), ceil_le hd, ←Nat.mul_assoc, Nat.mul_le_mul_right_iff hc]
    exact Nat.le_antisymm ((eq _).2 (Nat.le_refl _)) ((eq _).1 (Nat.le_refl _))

/-- Aligning the significand to bit 63 scales the numerator and denominator
    by the same factor, preserving both roundings across the integral binades. -/
theorem aligned_quotient (up : Bool) (lo : 1023 ≤ v.exponent) (hi : v.exponent < 1087) :
    (mag v * 2^11 - offset up) / 2^(1086-v.exponent) + offset up =
      (if 1075 ≤ v.exponent then whole v else fraction up v) := by
  have pos : 0 < mag v := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (mag_low (by omega))
  rw [←quotient_formula (Nat.mul_pos pos (Nat.two_pow_pos 11))]
  by_cases high : 1075 ≤ v.exponent
  · rw [if_pos high, show 11 = v.exponent - 1075 + (1086 - v.exponent) by omega,
      Nat.pow_add, ←Nat.mul_assoc]
    simpa [whole, quotient_integral] using
      quotient_scale up (whole v) 1 (2^(1086-v.exponent)) (by decide) (Nat.two_pow_pos _)
  · rw [if_neg high, show 1086 - v.exponent = 1075 - v.exponent + 11 by omega,
      Nat.pow_add, quotient_scale up _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)]
    exact quotient_formula pos

private theorem fields_bound (valid : Valid .binary64 v) (out : byExponent up v = some n) : n < 2^64 := by
  have one := offset_le up
  unfold byExponent at out
  split at out
  · split at out <;> cases out; decide
  split at out <;> try contradiction
  split at out
  · split at out <;> cases out <;> omega
  · split at out <;> have same := Option.some.inj out
    · have top := whole_bound valid (by assumption) (by assumption)
      omega
    · have := fraction_bound (up := up) valid (by omega)
      omega

theorem result_bound (raw : Raw .binary64) (out : result up (decode .binary64 raw) = some n) : n < 2^64 :=
  fields_bound (unpack_valid ..) ((decode_field raw).symm.trans out)

end Unsigned

end ViveProofs.Arithmetic.Floating
