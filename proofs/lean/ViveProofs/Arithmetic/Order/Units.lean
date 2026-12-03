-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Pattern

/-!
# Exact finite ordering by integer multiples of the smallest subnormal

At each precision every finite magnitude is an integer multiple of
2 raised to the minimum scale. A stored exponent e contributes a
factor 2^(e−1) to this count, with truncated subtraction at zero.
The significand bounds separate successive binades, including
the common spacing of the subnormals and first normal binade.
For valid fields, order on these exact counts is order on the
unsigned exponent and fraction. Reflection across zero produces
the signed order, with a single mathematical zero.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision Raw Number)
open Floating (Fields Valid magnitude significand)

variable {p : Precision} {v w : Fields}

def minScale (p : Precision) := 1 - p.bias - p.fractionBits
def units (p : Precision) (x : Fields) := significand p x * 2^(x.exponent-1)

theorem scale_offset (p : Precision) (v : Fields) :
    (Floating.scale p v - minScale p).toNat = v.exponent - 1 := by
  change ((↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits - (1 - p.bias - p.fractionBits)).toNat = _
  omega

private theorem units_before (h : Valid p v) (edge : v.exponent < w.exponent) : units p v < units p w := by
  have hi := h.2
  have power := Nat.two_pow_pos (v.exponent-1)
  have lower : p.unit ≤ significand p w := by
    rw [significand, if_neg (by omega)]
    omega
  have upper : significand p v * 2^(v.exponent-1) < p.unit * 2^v.exponent := by
    by_cases zero : v.exponent = 0
    · simpa [significand, zero] using hi
    · have small : significand p v < p.unit*2 := by rw [significand, if_neg zero]; omega
      have count : 2^v.exponent = 2*2^(v.exponent-1) := by
        rw [Nat.mul_comm, ← Nat.pow_succ, show (v.exponent - 1).succ = v.exponent by omega]
      rw [count, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right small power
  have top : 2^v.exponent ≤ 2^(w.exponent-1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le upper (Nat.mul_le_mul lower top)

private theorem magnitude_before (h : Valid p v) (edge : v.exponent < w.exponent) : magnitude p v < magnitude p w := by
  have hi := (Floating.head_lt h).mpr edge
  exact Nat.lt_of_lt_of_le hi (Nat.le_add_right ..)

theorem units_lt (hx : Valid p v) (hy : Valid p w) :
    units p v < units p w ↔ magnitude p v < magnitude p w := by
  rcases Nat.lt_trichotomy v.exponent w.exponent with lo|eq|hi
  · exact iff_of_true (units_before hx lo) (magnitude_before hx lo)
  · rw [units, units, eq, Nat.mul_lt_mul_right (Nat.two_pow_pos _)]
    simp only [significand, magnitude, eq, Nat.add_lt_add_iff_left]
  · have := units_before hy hi
    have := magnitude_before hy hi
    omega

theorem units_zero (p : Precision) (v : Fields) : units p v = 0 ↔ magnitude p v = 0 := by
  have pos : p.unit ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  by_cases e : v.exponent = 0
  · simp [units, significand, magnitude, e]
  · have pow : 2^(v.exponent-1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    simp [units, significand, magnitude, e, Nat.mul_eq_zero, pos, pow]

def signed (negative : Bool) (n : Nat) : Int := if negative then -(n : Int) else n
def count (p : Precision) (v : Fields) := signed v.negative (units p v)
def code (p : Precision) (v : Fields) := signed v.negative (magnitude p v)

theorem count_lt (hx : Valid p v) (hy : Valid p w) : count p v < count p w ↔ code p v < code p w := by
  have h := units_lt hx hy
  have t := units_lt hy hx
  have z := units_zero p v
  have r := units_zero p w
  unfold count code signed
  cases v.negative <;> cases w.negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end ViveProofs.Arithmetic.Order
