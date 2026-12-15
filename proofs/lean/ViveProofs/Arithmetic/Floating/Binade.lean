-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Nearest

/-!
# Selecting the binary rounding grid

`Below n d t` tests whether n/d is below 2^t by cross multiplication.
`Binade` specifies the unique exponent whose interval contains n/d.
Core uses the integer logarithm of n when d = 1. Other ratios use the
difference of integer logarithms and one comparison. `Grid` also
applies the format's minimum normal exponent so that every subnormal
shares the same spacing.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

/-- The exact ratio n/d is smaller than 2^t. -/
def Below (n d : Nat) (t : Int) : Prop :=
  n * 2 ^ (-t).toNat < d * 2 ^ t.toNat

theorem Below.mono (h : Below n d lo) (le : lo ≤ hi) : Below n d hi := by
  have left : (-hi).toNat ≤ (-lo).toNat := by omega
  have right : lo.toNat ≤ hi.toNat := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) left))
    (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) right)))

/-- The half-open interval [2^t, 2^(t+1)). -/
def Binade (n d : Nat) (t : Int) : Prop := ¬ Below n d t ∧ Below n d (t + 1)

theorem Binade.unique (a : Binade n d e) (b : Binade n d f) : e = f := by
  by_cases h : e = f
  · exact h
  rcases (show e + 1 ≤ f ∨ f + 1 ≤ e by omega) with below | above
  · exact (b.1 (a.2.mono below)).elim
  · exact (a.1 (b.2.mono above)).elim

private theorem below_of_powers {a b : Nat} (left : n < 2 ^ a) (right : 2 ^ b ≤ d)
    (diff : (a : Int) ≤ (b : Int) + t) : Below n d t := by
  have smaller : a + (-t).toNat ≤ b + t.toNat := by omega
  calc
    n * 2 ^ (-t).toNat < 2 ^ a * 2 ^ (-t).toNat :=
      Nat.mul_lt_mul_of_pos_right left (Nat.two_pow_pos _)
    _ = 2 ^ (a + (-t).toNat) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ (b + t.toNat) := Nat.pow_le_pow_right (by decide) smaller
    _ = 2 ^ b * 2 ^ t.toNat := Nat.pow_add ..
    _ ≤ d * 2 ^ t.toNat := Nat.mul_le_mul_right _ right

theorem below_nat (n k : Nat) : Below n 1 k ↔ n < 2 ^ k := by
  simp [Below, show (-(k : Int)).toNat = 0 by omega]

theorem nat_binade (hn : 0 < n) : Binade n 1 (n.log2 : Int) := by
  rw [Binade, show (n.log2 : Int) + 1 = ↑(n.log2 + 1) by omega, below_nat, below_nat]
  exact ⟨Nat.not_lt.mpr (Nat.log2_self_le (Nat.ne_of_gt hn)), Nat.lt_log2_self⟩

theorem logRatio_binade (hn : 0 < n) (hd : 0 < d) : Binade n d (Vive.IEEE.logRatio n d) := by
  by_cases one : d = 1
  · subst d; exact nat_binade hn
  let k := (n.log2 : Int) - (d.log2 : Int)
  have hi : Below n d (k + 1) :=
    below_of_powers Nat.lt_log2_self (Nat.log2_self_le (Nat.ne_of_gt hd)) (by dsimp [k]; omega)
  have lo : ¬ Below n d (k - 1) := by
    have h : Below d n (-(k - 1)) :=
      below_of_powers Nat.lt_log2_self (Nat.log2_self_le (Nat.ne_of_gt hn)) (by dsimp [k]; omega)
    unfold Below at h ⊢
    rw [Int.neg_neg] at h
    omega
  simp only [logRatio, beq_iff_eq, one, ↓reduceIte, Nat.shiftLeft_eq]
  split
  · exact ⟨Nat.not_lt.mpr (by assumption), hi⟩
  · have mid : Below n d k := Nat.lt_of_not_ge (by assumption)
    exact ⟨lo, by simpa using mid⟩

theorem logRatio_iff (hn : 0 < n) (hd : 0 < d) : Vive.IEEE.logRatio n d = t ↔ Binade n d t :=
  ⟨fun eq => eq ▸ logRatio_binade hn hd, (logRatio_binade hn hd).unique⟩

/-- The exact magnitude is n/d times 2^scale. Choose its binade when
    normal, or the minimum normal binade if the magnitude is smaller. -/
def Grid (p : Precision) (n d : Nat) (scale e : Int) : Prop :=
  1 - p.bias ≤ e ∧ (e = 1 - p.bias ∨ ¬ Below n d (e - scale)) ∧
    Below n d (e + 1 - scale)

theorem Grid.unique (a : Grid p n d scale e) (b : Grid p n d scale f) : e = f := by
  obtain ⟨minA, a, upperA⟩ := a
  obtain ⟨minB, b, upperB⟩ := b
  rcases (show e < f ∨ e = f ∨ f < e by omega) with less | same | more
  · rcases b with edge | lower
    · omega
    · exact (lower (upperA.mono (by omega))).elim
  · exact same
  · rcases a with edge | lower
    · omega
    · exact (lower (upperB.mono (by omega))).elim

theorem grid_spec (p : Precision) (scale : Int) (hn : 0 < n) (hd : 0 < d) :
    Grid p n d scale (max (1 - p.bias) (Vive.IEEE.logRatio n d + scale)) := by
  obtain ⟨low, high⟩ := logRatio_binade hn hd
  by_cases sub : Vive.IEEE.logRatio n d + scale ≤ 1 - p.bias
  · rw [Int.max_eq_left sub]
    exact ⟨Int.le_refl _, Or.inl rfl, high.mono (by omega)⟩
  · rw [Int.max_eq_right (by omega)]
    exact ⟨by omega, Or.inr (by simpa using low), high.mono (by omega)⟩

/-- Compare against an integer power of two on the shifted grid.
    Multiplying both sides by the same power of two clears the shift. -/
theorem below_scaled (n d k : Nat) (t : Int) :
    Below n d ((k : Int) - t) ↔ n * 2 ^ t.toNat < d * 2 ^ (-t).toNat * 2 ^ k := by
  let h := min k t.toNat
  have expandA : (-((k : Int) - t)).toNat + h = t.toNat := by dsimp [h]; omega
  have expandB : ((k : Int) - t).toNat + h = (-t).toNat + k := by dsimp [h]; omega
  unfold Below
  rw [← Nat.mul_lt_mul_right (Nat.two_pow_pos h)]
  simp only [Nat.mul_assoc, ← Nat.pow_add, expandA, expandB]

/-- Shift that expresses the exact magnitude in units of the binade e. -/
def gridShift (p : Precision) (scale e : Int) := scale - e + p.fractionBits

theorem Grid.upper (g : Grid p n d scale e) :
    n * 2 ^ (gridShift p scale e).toNat <
      (d * 2 ^ (-(gridShift p scale e)).toNat) * (2 * p.unit) := by
  have h := g.2.2
  have eq : (↑(p.fractionBits + 1) : Int) - gridShift p scale e = e + 1 - scale := by
    unfold gridShift
    omega
  rw [← eq, below_scaled] at h
  simpa [Precision.unit, Nat.pow_succ, Nat.mul_comm] using h

theorem Grid.lower (g : Grid p n d scale e) (normal : e ≠ 1 - p.bias) :
    (d * 2 ^ (-(gridShift p scale e)).toNat) * p.unit ≤ n * 2 ^ (gridShift p scale e).toNat := by
  have h := g.2.1.resolve_left normal
  have eq : (p.fractionBits : Int) - gridShift p scale e = e - scale := by
    unfold gridShift
    omega
  rw [← eq, below_scaled] at h
  exact Nat.le_of_not_gt h

/-- Rounding can carry at most one binade. A result below the implicit
    leading bit is possible only on the minimum normal grid. -/
theorem Grid.bounds (g : Grid p n d scale e) (positive : 0 < d)
    (rounded : GridNearest n d (gridShift p scale e) q) :
    q ≤ 2 * p.unit ∧ (q < p.unit → e = 1 - p.bias) := by
  have den := Nat.mul_pos positive (Nat.two_pow_pos (-(gridShift p scale e)).toNat)
  refine ⟨Nearest.le rounded den (Nat.le_of_lt g.upper), fun small => ?_⟩
  by_cases h : e = 1 - p.bias
  · exact h
  · exact (Nat.not_lt_of_ge (Nearest.ge rounded den (g.lower h)) small).elim

end ViveProofs.Arithmetic.Floating
