-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Packing

/-!
# Independence of the representation of a rational magnitude

A magnitude can be written as (n/d) × 2^t with many choices of
coefficient, denominator and scale. `Same` expresses equality by
cross multiplication after aligning the powers. With both denominators
positive, the nearest-even packer gives identical bits for equal
magnitudes and the same sign, including at underflow and overflow.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

/-- Equality of (n/d) × 2^t and (m/b) × 2^u. -/
def Same (n d : Nat) (t : Int) (m b : Nat) (u : Int) : Prop :=
  n * b * 2 ^ (t - u).toNat = m * d * 2 ^ (u - t).toNat

theorem Same.symm (h : Same n d t m b u) : Same m b u n d t := Eq.symm h

theorem Same.zero_iff (h : Same n d t m b u) (hd : 0 < d) (hb : 0 < b) : n = 0 ↔ m = 0 := by
  have pos : ∀ a b k : Nat, 0 < b → (a * b * 2 ^ k = 0 ↔ a = 0) := by
    intro a b k positive
    simp [Nat.mul_eq_zero, Nat.ne_of_gt positive, Nat.ne_of_gt (Nat.two_pow_pos k)]
  rw [← pos n b (t - u).toNat hb, h, pos m d (u - t).toNat hd]

/-- Cross multiplication in units of 2^k. -/
theorem Same.atPower (same : Same n d t m b u) (k : Int) :
    (n * 2 ^ (t - k).toNat) * (b * 2 ^ (k - u).toNat) =
      (m * 2 ^ (u - k).toNat) * (d * 2 ^ (k - t).toNat) := by
  let extra := (t - k).toNat + (k - u).toNat - (t - u).toNat
  have left : (t - k).toNat + (k - u).toNat = (t - u).toNat + extra := by dsimp [extra]; omega
  have right : (u - k).toNat + (k - t).toNat = (u - t).toNat + extra := by dsimp [extra]; omega
  have expand (a b i j : Nat) : (a * 2 ^ i) * (b * 2 ^ j) = a * b * 2 ^ (i + j) := by
    rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  simp only [expand, left, right, Nat.pow_add, ← Nat.mul_assoc]
  rw [same]

private theorem cross_lt_iff (same : n * b = m * d) (hd : 0 < d) (hb : 0 < b) :
    n < d ↔ m < b := by
  rw [← Nat.mul_lt_mul_right hb, same, Nat.mul_comm d b, Nat.mul_lt_mul_right hd]

theorem Same.below_iff (same : Same n d t m b u) (hd : 0 < d) (hb : 0 < b) (k : Int) :
    Below n d (k - t) ↔ Below m b (k - u) := by
  unfold Below
  rw [show -(k - t) = t - k by omega, show -(k - u) = u - k by omega]
  exact cross_lt_iff (same.atPower k) (Nat.mul_pos hd (Nat.two_pow_pos _))
    (Nat.mul_pos hb (Nat.two_pow_pos _))

theorem Same.grid_iff (same : Same n d t m b u) (hd : 0 < d) (hb : 0 < b) :
    Grid p n d t e ↔ Grid p m b u e := by
  simp only [Grid, same.below_iff hd hb]

private theorem nearest_factors (hk : 0 < k) : Nearest (n * k) (d * k) q ↔ Nearest n d q := by
  have expand (x y : Nat) : Nearest x y q ↔
      2 * (y * q) ≤ 2 * x + y ∧ 2 * x ≤ 2 * (y * q) + y ∧
      (2 * (y * q) = 2 * x + y ∨ 2 * x = 2 * (y * q) + y → q % 2 = 0) :=
    ⟨fun h => ⟨h.lower, h.upper, h.tie⟩, fun ⟨l, u, t⟩ => ⟨l, u, t⟩⟩
  have a : 2 * (d * k * q) = (2 * (d * q)) * k := by ac_rfl
  have c : 2 * (n * k) = (2 * n) * k := (Nat.mul_assoc ..).symm
  simp only [expand, a, c, ← Nat.add_mul, Nat.mul_le_mul_right_iff hk, Nat.mul_right_cancel_iff hk]

private theorem cross_nearest_iff (same : n * b = m * d) (hd : 0 < d) (hb : 0 < b) :
    Nearest n d q ↔ Nearest m b q := by
  rw [← nearest_factors hb, same, Nat.mul_comm d b, nearest_factors hd]

theorem Same.nearest_iff (same : Same n d t m b u) (hd : 0 < d) (hb : 0 < b) (k : Int) :
    GridNearest n d (t - k) q ↔ GridNearest m b (u - k) q := by
  unfold GridNearest
  rw [show -(t - k) = k - t by omega, show -(u - k) = k - u by omega]
  exact cross_nearest_iff (same.atPower k) (Nat.mul_pos hd (Nat.two_pow_pos _))
    (Nat.mul_pos hb (Nat.two_pow_pos _))

theorem Same.rounding (same : Same n d t m b u) (hd : 0 < d) (hb : 0 < b)
    (r : Rounding p s n d t v) : Rounding p s m b u v := by
  have zero := same.zero_iff hd hb
  cases r with
  | zero h => exact .zero (zero.mp h)
  | @positive e q v nonzero grid rounded result =>
    have pos : 0 < m := Nat.pos_of_ne_zero (mt zero.mpr (Nat.ne_of_gt nonzero))
    refine .positive pos ((same.grid_iff hd hb).mp grid) ?_ result
    have shift (x : Int) : gridShift p x e = x - (e - p.fractionBits) := by unfold gridShift; omega
    rw [shift] at rounded ⊢
    exact (same.nearest_iff hd hb _).mp rounded

theorem Same.pack_eq (same : Same n d t m b u) (hd : 0 < d) (hb : 0 < b) :
    pack p s n d t = pack p s m b u := by
  exact (pack_iff hd).mpr (same.symm.rounding hb hd (pack_spec p s m b u hb))

end ViveProofs.Arithmetic.Floating
