-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE

/-!
# VC-007 · Round to nearest, ties to even

`Nearest n d q` describes the cell of a nonnegative integer q on a
uniform grid. The exact value n/d is at most half a unit from q.
The endpoints of the cell belong to q only if q is even.

`nearestEven_iff` characterizes the executable rounding function on
any ratio with positive denominator after an arbitrary binary scaling.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

structure Nearest (n d q : Nat) : Prop where
  lower : 2 * (d * q) ≤ 2 * n + d
  upper : 2 * n ≤ 2 * (d * q) + d
  tie : 2 * (d * q) = 2 * n + d ∨ 2 * n = 2 * (d * q) + d → q % 2 = 0

/-- Work with integers by moving a negative shift into the denominator. -/
def GridNearest (n d : Nat) (shift : Int) (q : Nat) :=
  Nearest (n * 2 ^ shift.toNat) (d * 2 ^ (-shift).toNat) q

private theorem quotient_nearest (n d : Nat) (positive : 0 < d) :
    Nearest n d (if d < 2 * (n % d) || (d == 2 * (n % d) && n / d % 2 == 1)
      then n / d + 1 else n / d) := by
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n positive
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  split
  · constructor <;> simp only [Nat.mul_succ] <;> omega
  · constructor <;> omega

theorem nearestEven_spec (positive : 0 < d) : GridNearest n d e (nearestEven n d e) := by
  have up : (max e 0).toNat = e.toNat := by omega
  have down : (max (-e) 0).toNat = (-e).toNat := by omega
  simp only [GridNearest, nearestEven, up, down]
  exact quotient_nearest _ _ (Nat.mul_pos positive (Nat.two_pow_pos _))

namespace Nearest

theorem exact (positive : 0 < d) : Nearest (d * q) d q := by
  constructor <;> omega

private theorem apart (h : q < r) (d : Nat) : d * q + d ≤ d * r := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left d h

theorem le (h : Nearest n d q) (positive : 0 < d) (bound : n ≤ d * r) : q ≤ r := by
  by_cases larger : q ≤ r
  · exact larger
  have diff := apart (Nat.lt_of_not_ge larger) d
  have := h.lower
  omega

theorem ge (h : Nearest n d q) (positive : 0 < d) (bound : d * r ≤ n) : r ≤ q := by
  by_cases smaller : r ≤ q
  · exact smaller
  have diff := apart (Nat.lt_of_not_ge smaller) d
  have := h.upper
  omega

/-- Distance between the numerator and the scaled candidate. -/
def error (n d q : Nat) := max n (d * q) - min n (d * q)

/-- The selected integer minimizes the distance to the exact ratio.
    Any other equally close integer is odd. -/
theorem closest (h : Nearest n d q) (positive : 0 < d) (r : Nat) :
    error n d q ≤ error n d r ∧ (q ≠ r → error n d q = error n d r → q % 2 = 0 ∧ r % 2 = 1) := by
  have lo := h.lower
  have hi := h.upper
  unfold error
  rcases Nat.lt_trichotomy q r with smaller | rfl | larger
  · have diff := apart smaller d
    refine ⟨by omega, fun _ same => ?_⟩
    have even := h.tie (Or.inr (by omega))
    have eq : d * r = d * (q + 1) := by rw [Nat.mul_succ]; omega
    have next := Nat.eq_of_mul_eq_mul_left positive eq
    omega
  · simp
  · have diff := apart larger d
    refine ⟨by omega, fun _ same => ?_⟩
    have even := h.tie (Or.inl (by omega))
    have eq : d * q = d * (r + 1) := by rw [Nat.mul_succ]; omega
    have next := Nat.eq_of_mul_eq_mul_left positive eq
    omega

theorem unique (h : Nearest n d q) (positive : 0 < d) (other : Nearest n d r) : q = r := by
  obtain ⟨le, ties⟩ := h.closest positive r
  obtain ⟨ge, reverse⟩ := other.closest positive q
  by_cases different : q = r
  · exact different
  have eq := Nat.le_antisymm le ge
  have := (ties different eq).1
  have := (reverse (Ne.symm different) eq.symm).2
  omega

end Nearest

theorem nearestEven_iff (positive : 0 < d) :
    nearestEven n d e = q ↔ GridNearest n d e q := by
  constructor
  · rintro rfl
    exact nearestEven_spec positive
  · exact Nearest.unique (nearestEven_spec positive) (Nat.mul_pos positive (Nat.two_pow_pos _))

theorem nearestEven_exact (positive : 0 < d) (equal : n * 2 ^ e.toNat = (d * 2 ^ (-e).toNat) * q) :
    nearestEven n d e = q := by
  rw [nearestEven_iff positive, GridNearest, equal]
  exact Nearest.exact (Nat.mul_pos positive (Nat.two_pow_pos _))

end ViveProofs.Arithmetic.Floating
