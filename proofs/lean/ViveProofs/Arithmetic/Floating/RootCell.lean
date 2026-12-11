-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Sqrt
import ViveProofs.Arithmetic.Floating.Conversion

/-!
# Nearest square root on an integer grid

The square root of a positive dyadic magnitude belongs to the binade
whose endpoints, squared, enclose the input. On a grid with spacing
2^k, the rounded coefficient q lies between the two half-integer
midpoints. `RootCell` states this by squaring both midpoints and
clearing their denominators. The inequalities are strict because an
integer radicand can never equal the square of a half-integer.

`integerRoot_iff` relates the equation for Core's integer square root
to this cell. `RootBinade.rounded_bounds` bounds the rounded root
in units of the selected grid spacing.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

private theorem square_le (a b : Nat) (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h

private theorem square_lt (a b : Nat) (h : a < b) : a * a < b * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h)) (Nat.mul_lt_mul_of_pos_right h (by omega))

private theorem double_square (q : Nat) : (2 * q) * (2 * q) = 4 * (q * q) := by
  rw [Nat.mul_mul_mul_comm]

/-- The square root of n/d lies in the cell centered at q, strictly
    between each applicable half-integer and q's neighbor across it. -/
structure RootCell (n d q : Nat) : Prop where
  lower : 0 < q → (2 * q - 1) * (2 * q - 1) * d < 4 * n
  upper : 4 * n < (2 * q + 1) * (2 * q + 1) * d

theorem RootCell.unique (a : RootCell n d q) (b : RootCell n d r) : q = r := by
  have apart : ∀ q r, RootCell n d q → RootCell n d r → ¬ q < r := by
    intro q r x y lt
    have h := Nat.mul_le_mul_right d (square_le (2 * q + 1) (2 * r - 1) (by omega))
    have := x.upper
    have := y.lower (by omega)
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (apart r q b a)) (Nat.le_of_not_gt (apart q r a b))

theorem RootCell.bounds (h : RootCell n d q) (low : a * a * d ≤ n) (high : n ≤ b * b * d) :
    a ≤ q ∧ q ≤ b := by
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have cmp := Nat.mul_le_mul_right d (square_le (2 * q + 1) (2 * a) (by omega))
    rw [double_square, Nat.mul_assoc 4] at cmp
    have := h.upper
    omega
  · apply Nat.le_of_not_gt
    intro lt
    have cmp := Nat.mul_le_mul_right d (square_le (2 * b) (2 * q - 1) (by omega))
    rw [double_square, Nat.mul_assoc 4] at cmp
    have := h.lower (by omega)
    omega

theorem integerRoot_spec (n : Nat) : RootCell n 1 (IntegerSqrt.nearest n) := by
  let q := IntegerSqrt.floor n
  have h : q * q ≤ n ∧ n < (q + 1) * (q + 1) := IntegerSqrt.floor_bounds n
  have mid : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by
    simp +arith [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  change RootCell n 1 (if q * q + q < n then q + 1 else q)
  split
  · constructor
    · intro _
      rw [Nat.mul_one, show 2 * (q + 1) - 1 = 2 * q + 1 by omega, mid]
      omega
    · have cmp := square_le (2 * (q + 1)) (2 * (q + 1) + 1) (by omega)
      rw [double_square] at cmp
      omega
  · constructor
    · intro pos
      have cmp := square_lt (2 * q - 1) (2 * q) (by omega)
      rw [double_square] at cmp
      omega
    · rw [Nat.mul_one, mid]
      omega

theorem integerRoot_iff (n q : Nat) : IntegerSqrt.nearest n = q ↔ RootCell n 1 q :=
  ⟨fun eq => eq ▸ integerRoot_spec n, (integerRoot_spec n).unique⟩

/-- The magnitude n × 2^t lies in [2^(2e), 2^(2(e+1))). -/
def RootBinade (n : Nat) (t e : Int) : Prop :=
  ¬ Below n 1 (2 * e - t) ∧ Below n 1 (2 * (e + 1) - t)

theorem RootBinade.unique (a : RootBinade n t e) (b : RootBinade n t f) : e = f := by
  rcases (show e < f ∨ e = f ∨ f < e by omega) with h | h | h
  · exact (b.1 (a.2.mono (by omega))).elim
  · exact h
  · exact (a.1 (b.2.mono (by omega))).elim

theorem rootBinade_spec (hn : 0 < n) : RootBinade n t (((n.log2 : Int) + t) / 2) := by
  obtain ⟨lo, hi⟩ := nat_binade hn
  exact ⟨fun less => lo (less.mono (by omega)), hi.mono (by omega)⟩

/-- A finite positive binary32 or binary64 value has a square root
    strictly below the highest binade and at least normal, even for
    the smallest positive subnormal. Its scaled radicand is integral. -/
theorem RootBinade.range (g : RootBinade n t e) (hn : 0 < n) (f : Finite p n t) :
    1 - p.bias ≤ e ∧ e < p.bias ∧ 2 * (e - p.fractionBits) ≤ t := by
  have eq := g.unique (rootBinade_spec hn)
  have := log2_unit_bound f.fits
  have := f.low
  have := f.high
  have := fraction_lt_bias p
  omega

/-- Compare the squared midpoints in units of 2^(2k). -/
def RootNearest (n : Nat) (t k : Int) (q : Nat) : Prop :=
  RootCell (n * 2 ^ (t - 2 * k).toNat) (2 ^ (2 * k - t).toNat) q

theorem rootNearest_spec (shift : 2 * k ≤ t) :
    RootNearest n t k (IntegerSqrt.nearest (n <<< (t - 2 * k).toNat)) := by
  have neg : (2 * k - t).toNat = 0 := by omega
  rw [RootNearest, neg, Nat.pow_zero, Nat.shiftLeft_eq]
  exact integerRoot_spec _

theorem RootBinade.squares {p : Precision} (g : RootBinade n t e) :
    let shift := t - 2 * (e - p.fractionBits)
    p.unit * p.unit * 2 ^ (-shift).toNat ≤ n * 2 ^ shift.toNat ∧
    n * 2 ^ shift.toNat < (2 * p.unit) * (2 * p.unit) * 2 ^ (-shift).toNat := by
  let shift := t - 2 * (e - p.fractionBits)
  have bound (i : Nat) : Below n 1 (2 * (e + i) - t) ↔
      n * 2 ^ shift.toNat < (p.unit * 2 ^ i) * (p.unit * 2 ^ i) * 2 ^ (-shift).toNat := by
    let r := p.fractionBits + i
    have expr : (↑(r + r) : Int) - shift = 2 * (e + i) - t := by dsimp [r, shift]; omega
    rw [← expr, below_scaled]
    simp only [Nat.pow_add, r, Nat.one_mul, Precision.unit, Nat.mul_comm]
  have lo := g.1
  have hi := g.2
  have lo' := bound 0
  have hi' := bound 1
  simp at lo' hi'
  rw [lo'] at lo
  rw [hi'] at hi
  refine ⟨Nat.le_of_not_gt lo, ?_⟩
  simpa only [Nat.mul_comm p.unit 2] using hi

theorem RootBinade.rounded_bounds {p : Precision} (g : RootBinade n t e)
    (cell : RootNearest n t (e - p.fractionBits) q) : p.unit ≤ q ∧ q ≤ 2 * p.unit := by
  obtain ⟨lo, hi⟩ := g.squares (p := p)
  let shift := t - 2 * (e - p.fractionBits)
  have eq : 2 * (e - (p.fractionBits : Int)) - t = -shift := by dsimp [shift]; omega
  rw [RootNearest, eq] at cell
  exact cell.bounds lo (Nat.le_of_lt hi)

end ViveProofs.Arithmetic.Floating
