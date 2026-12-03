-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Packing

/-!
# Exact representability on the floating-point grid

`Grid.decode_exact` states that a rational magnitude equal to an integer
number of units on its selected grid decodes exactly, provided the
exponent is within the format's range. It applies to both normal and
subnormal values. `decode_pack_small_nat` specializes it to all integers
with at most 24 or 53 magnitude bits.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

theorem nat_binade (hn : 0 < n) : Binade n 1 (n.log2 : Int) := by
  have h := Nat.log2_self_le (Nat.ne_of_gt hn)
  have u : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  unfold Binade Below
  have neg : (-(↑n.log2 : Int)).toNat = 0 := by omega
  have neg' : (-((↑n.log2 : Int) + 1)).toNat = 0 := by omega
  have next : ((↑n.log2 : Int) + 1).toNat = n.log2 + 1 := by omega
  simp only [neg, neg', next, Int.toNat_ofNat, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  omega

/-- The grid for a positive dyadic magnitude with coefficient n and scale t. -/
theorem nat_grid (p : Precision) (t : Int) (hn : 0 < n) :
    Grid p n 1 t (max (1 - p.bias) ((n.log2 : Int) + t)) := by
  have h := grid_spec p t hn Nat.zero_lt_one
  rw [(logRatio_iff hn Nat.zero_lt_one).mpr (nat_binade hn)] at h
  exact h

theorem GridResult.finite_value (r : GridResult p s e q v) (high : e ≤ p.bias)
    (fits : q < 2 * p.unit) : value p v = .finite s q (e - p.fractionBits) := by
  have bound := special_bias p
  cases r with
  | overflow h => omega
  | carry lo hi top => omega
  | subnormal bottom tiny =>
    simp [value, special_pos, significand, scale, bottom]
  | normal lo hi lead small =>
    have norm : (e + p.bias).toNat < p.special := by omega
    have nz : (e + p.bias).toNat ≠ 0 := by omega
    simp only [value, significand, scale, norm, nz, ↓reduceIte, Number.finite.injEq, true_and]
    change p.unit + (q - p.unit) = q ∧
      (↑(max 1 (e + p.bias).toNat) : Int) - p.bias - p.fractionBits = e - p.fractionBits
    omega

/-- On an exact grid point, decoding recovers the coefficient and power
    of that point. The required equality expresses divisibility after
    multiplication by the power of two that clears the grid spacing. -/
theorem Grid.decode_exact (g : Grid p n d t e) (hn : 0 < n) (hd : 0 < d)
    (finite : e ≤ p.bias)
    (equal : n * 2 ^ (gridShift p t e).toNat = (d * 2 ^ (-(gridShift p t e)).toNat) * q) :
    decode p (pack p s n d t) = .finite s q (e - p.fractionBits) := by
  have denom := Nat.mul_pos hd (Nat.two_pow_pos (-(gridShift p t e)).toNat)
  have hi := g.upper
  rw [equal] at hi
  have fits := (Nat.mul_lt_mul_left denom).mp hi
  have near : GridNearest n d (gridShift p t e) q := by
    rw [GridNearest, equal]
    exact Nearest.exact denom
  rw [decode_eq]
  have spec := pack_spec p s n d t hd
  unfold Rounded at spec
  generalize unpack p (pack p s n d t) = v at spec ⊢
  cases spec with
  | zero zero => omega
  | positive _ gr r out =>
    cases gr.unique g
    cases Nearest.unique r denom near
    exact out.finite_value finite fits

theorem log2_unit_bound {p : Precision} (fits : n < 2 * p.unit) : n.log2 ≤ p.fractionBits := by
  by_cases h : n = 0
  · simp [h]
  have bits : n.log2 < p.fractionBits + 1 := (Nat.log2_lt h).mpr (by
    simpa [Precision.unit, Nat.pow_succ, Nat.mul_comm] using fits)
  omega

/-- Left normalization preserves any significand that fits, down to
    the smallest subnormal scale and up to the greatest binade. -/
theorem decode_pack_small (p : Precision) (s : Bool) (fits : n < 2 * p.unit)
    (low : 1 - p.bias - p.fractionBits ≤ t) (high : (n.log2 : Int) + t ≤ p.bias) :
    ∃ m k, decode p (pack p s n 1 t) = .finite s m k ∧
      n * 2 ^ (t - k).toNat = m * 2 ^ (k - t).toNat := by
  by_cases h : n = 0
  · subst n
    exact ⟨0, _, decode_zero p s, by simp⟩
  have positive := Nat.pos_of_ne_zero h
  have bound := log2_unit_bound fits
  let e := max (1 - p.bias) ((n.log2 : Int) + t)
  let k := e - p.fractionBits
  have kt : k ≤ t := by dsimp [k, e]; omega
  have bias := bias_pos p
  have fin : e ≤ p.bias := by dsimp [e]; omega
  have shift : gridShift p t e = t - k := by dsimp [gridShift, k]; omega
  have unshift : (k - t).toNat = 0 := by omega
  refine ⟨n * 2 ^ (t - k).toNat, k, ?_, by simp [unshift]⟩
  change decode p (pack p s n 1 t) = .finite s _ (e - p.fractionBits)
  have g : Grid p n 1 t e := nat_grid p t positive
  apply g.decode_exact positive Nat.zero_lt_one fin
  have inv : (-(gridShift p t e)).toNat = 0 := by omega
  rw [inv, shift]
  simp

theorem fraction_lt_bias (p : Precision) : (p.fractionBits : Int) < p.bias := by
  cases p <;> decide

/-- All integers with at most 24 magnitude bits for binary32, or 53
    magnitude bits for binary64, are transported exactly with either sign. -/
theorem decode_pack_small_nat (p : Precision) (s : Bool) (fits : n < 2 * p.unit) :
    ∃ m k, decode p (pack p s n 1 0) = .finite s m k ∧
      n * 2 ^ (-k).toNat = m * 2 ^ k.toNat := by
  have digits := fraction_lt_bias p
  have limit := log2_unit_bound fits
  simpa using (decode_pack_small p s (t := 0) fits (by omega) (by omega))

end ViveProofs.Arithmetic.Floating
