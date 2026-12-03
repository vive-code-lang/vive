-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Integer
import ViveProofs.Arithmetic.Floating.Encoding

/-!
# Exact truncation thresholds

The truncation magnitude of a finite value is below 2^k precisely below
the encoding of that power. For an inclusive endpoint the entire
fractional interval [2^k, 2^k + 1) also qualifies. The first
excluded encoding advances 2^(fractionBits − k) steps when a unit
spans several encodings and one step when spacing is already integral.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient Floating

def magnitude (p : Precision) (v : Fields) := v.exponent * p.unit + v.fraction

def limit (p : Precision) (k : Nat) (inclusive : Bool) :=
  p.integerLimit k + if inclusive then 2 ^ (p.fractionBits - k) else 0

def endPoint (k : Nat) (inclusive : Bool) := 2 ^ k + if inclusive then 1 else 0

private theorem bias_bound (p : Precision) : 1 < p.bias ∧ p.bias.toNat + 64 < p.special :=
  by cases p <;> decide

private theorem whole_below (h : Valid p v) (lt : v.exponent < p.bias.toNat + k) :
    whole (significand p v) (scale p v) < 2 ^ k := by
  let m := significand p v
  let e := scale p v
  have := (bias_bound p).1
  have frac := h.2
  have bound : m < 2 * p.unit := by unfold m significand; split <;> omega
  have shift : p.fractionBits + 1 + e.toNat ≤ k + (-e).toNat := by
    unfold e scale
    change p.fractionBits + 1 + ((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits).toNat ≤
      k + (-((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits)).toNat
    omega
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  calc
    m * 2 ^ e.toNat < (2 * p.unit) * 2 ^ e.toNat := Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos _)
    _ = 2 ^ (p.fractionBits + 1 + e.toNat) := by simp [Precision.unit, Nat.pow_add, Nat.mul_comm]
    _ ≤ 2 ^ (k + (-e).toNat) := Nat.pow_le_pow_right (by decide) shift
    _ = _ := Nat.pow_add ..

private theorem whole_above (lt : p.bias.toNat + k < v.exponent) :
    2 ^ (k+1) ≤ whole (significand p v) (scale p v) := by
  let m := significand p v
  let e := scale p v
  have lead : p.unit ≤ m := by simp [m, significand, show v.exponent ≠ 0 by omega]
  have shift : k+1 + (-e).toNat ≤ p.fractionBits + e.toNat := by
    unfold e scale
    change k+1 + (-((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits)).toNat ≤
      p.fractionBits + ((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits).toNat
    omega
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  calc
    2 ^ (k+1) * 2 ^ (-e).toNat = 2 ^ (k+1 + (-e).toNat) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ (p.fractionBits + e.toNat) := Nat.pow_le_pow_right (by decide) shift
    _ = p.unit * 2 ^ e.toNat := Nat.pow_add ..
    _ ≤ m * 2 ^ e.toNat := Nat.mul_le_mul_right _ lead

private theorem whole_edge (eq : v.exponent = p.bias.toNat + k) :
    whole (significand p v) (scale p v) =
      2 ^ k + v.fraction * 2 ^ (k - p.fractionBits) / 2 ^ (p.fractionBits - k) := by
  let f := p.fractionBits
  have := (bias_bound p).1
  have norm : scale p v = (k : Int) - f := by
    change (↑(max 1 v.exponent) : Int) - p.bias - f = _
    omega
  have times : p.unit * 2 ^ (k-f) = 2 ^ k * 2 ^ (f-k) := by
    change 2 ^ f * _ = _
    rw [← Nat.pow_add, ← Nat.pow_add, show f + (k-f) = k + (f-k) by omega]
  simp only [whole, significand, if_neg (show v.exponent ≠ 0 by omega), norm,
    show ((k : Int) - f).toNat = k-f by omega,
    show (-((k : Int) - f)).toNat = f-k by omega, Nat.add_mul, times]
  rw [Nat.mul_comm (2^k), Nat.mul_add_div (Nat.two_pow_pos _)]

private theorem edge_lt (frac k f : Nat) :
    frac * 2 ^ (k - f) / 2 ^ (f - k) < 1 ↔ frac < 2 ^ (f - k) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.one_mul]
  by_cases le : k ≤ f
  · simp [show k-f = 0 by omega]
  · rw [show f-k = 0 by omega, Nat.pow_zero]
    have := Nat.two_pow_pos (k-f)
    simp [Nat.lt_one_iff, Nat.mul_eq_zero, Nat.ne_of_gt this]

theorem magnitude_iff (h : Valid p v) (k : Nat) (inclusive : Bool) :
    magnitude p v < limit p k inclusive ↔ whole (significand p v) (scale p v) < endPoint k inclusive := by
  unfold magnitude limit Precision.integerLimit endPoint
  have frac := h.2
  rcases Nat.lt_trichotomy v.exponent (p.bias.toNat + k) with lo | eq | hi
  · have := whole_below h lo
    have next : v.exponent * p.unit + p.unit ≤ (p.bias.toNat + k) * p.unit := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right p.unit lo
    omega
  · rw [whole_edge eq, eq]
    cases inclusive
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_lt_add_iff_left, Nat.not_lt_zero]
    · simp only [↓reduceIte, Nat.add_lt_add_iff_left, edge_lt]
  · have hi' := whole_above hi
    rw [Nat.pow_succ] at hi'
    have next : (p.bias.toNat + k) * p.unit + p.unit ≤ v.exponent * p.unit := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right p.unit hi
    have extra : 2 ^ (p.fractionBits-k) ≤ p.unit :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have pos := Nat.two_pow_pos k
    cases inclusive <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem limit_le_special (p : Precision) (hk : k ≤ 64) (inclusive : Bool) :
    limit p k inclusive ≤ p.special * p.unit := by
  have top := (bias_bound p).2
  have next := Nat.mul_le_mul_right p.unit (show (p.bias.toNat + k)+1 ≤ p.special by omega)
  rw [Nat.succ_mul] at next
  have extra : 2 ^ (p.fractionBits-k) ≤ p.unit :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  unfold limit Precision.integerLimit
  split <;> omega

theorem magnitude_finite (hk : k ≤ 64) (lt : magnitude p v < limit p k inclusive) :
    v.exponent < p.special := by
  have top := limit_le_special p hk inclusive
  unfold magnitude at lt
  exact Nat.lt_of_mul_lt_mul_right (show v.exponent * p.unit < p.special * p.unit by omega)

theorem magnitude_sign (h : Valid p v) : magnitude p v < signWeight p := by
  obtain ⟨exp, frac⟩ := h
  have top := Nat.mul_le_mul_right p.unit exp
  have width : p.special * p.unit + p.unit = signWeight p := by cases p <;> decide
  unfold magnitude
  omega

theorem limit_sign (p : Precision) (hk : k ≤ 64) (inclusive : Bool) : limit p k inclusive ≤ signWeight p :=
  Nat.le_trans (limit_le_special p hk inclusive) (by cases p <;> decide)

theorem power_fits (k : IntKind) : k.power ≤ 64 := by cases k <;> decide

def bound (k : IntKind) (negative : Bool) := if negative && !k.signed then 0 else k.power

theorem bound_fits (k : IntKind) (s : Bool) : bound k s ≤ 64 := by
  unfold bound
  split
  · decide
  · exact power_fits k

theorem contains_iff (k : IntKind) (s : Bool) (n : Nat) :
    k.contains (if s then -(n : Int) else n) ↔ n < endPoint (bound k s) (s && k.signed) := by
  cases k <;> cases s <;> simp [IntKind.contains, IntKind.signed, IntKind.power, bound, endPoint] <;> omega

theorem finite_iff (h : Valid p v) (k : IntKind) :
    magnitude p v < limit p (bound k v.negative) (v.negative && k.signed) ↔
      ∃ z, integral (value p v) = some z ∧ k.contains z := by
  by_cases e : v.exponent < p.special
  · simp only [value, e, ↓reduceIte, integral, Option.some.injEq]
    rw [magnitude_iff h, ← contains_iff]
    simp
  · have hi : ¬ magnitude p v < limit p (bound k v.negative) (v.negative && k.signed) :=
      fun lt => e (magnitude_finite (bound_fits ..) lt)
    simp only [hi, value, e, ↓reduceIte]
    split <;> simp [integral]

end ViveProofs.Arithmetic.Ambient
