-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.ExactGrid
import ViveProofs.Arithmetic.Floating.Observation
import Vive.Compiler.Correspondence.SignedWord.Representation

/-!
# Rounding a signed 64-bit integer to a floating-point representation

The standard conversion branches on bit 63, converts an unsigned
magnitude and applies the original sign. `signedConvert_iff`
identifies its exact result as nearest-even rounding of the
two's-complement integer. Modular subtraction gives the magnitude
even at the minimum signed input. Zero produces positive zero.
Every nonzero result is normal for both precisions, and every
integer with at most 24 or 53 magnitude bits converts exactly.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

open Vive.Compiler.Correspondence.SignedWord (integer integer_eq)

/-- The binary encoding nearest to the exact integer. The zero sign
    follows from the ordinary mathematical comparison against zero. -/
def IntegerBits (p : Precision) (n : Int) (v : Raw p) := Rounded p (decide (n < 0)) n.natAbs 1 0 v

/-- Branch on the high bit, convert the unsigned magnitude, and
    change the output sign for negative two's-complement values. -/
def signedConvert (p : Precision) (x : UInt64) :=
  if x < 0x8000000000000000 then ofWord p x else negate p (ofWord p (0 - x))

theorem Rounded.negated (h : Rounded p s n d t raw) : Rounded p (!s) n d t (negate p raw) := by
  have flips {v} (r : Rounding p s n d t v) : Rounding p (!s) n d t v.negated := by
    cases r with
    | zero z => exact .zero z
    | positive pos grid near shape =>
      apply Rounding.positive pos grid near
      cases shape with
      | overflow lim => exact .overflow lim
      | subnormal low tiny => exact .subnormal low tiny
      | normal lo hi l h => exact .normal lo hi l h
      | carry lo hi value => exact .carry lo hi value
  rw [Rounded, unpack_negate]
  exact flips h

theorem signedConvert_spec (p : Precision) (x : UInt64) : IntegerBits p (integer x) (signedConvert p x) := by
  unfold signedConvert IntegerBits
  have top := x.toNat_lt
  have splitAt : (x < 0x8000000000000000) ↔ (x.toNat < 2^63) := UInt64.lt_iff_toNat_lt
  rw [integer_eq]
  by_cases pos : x.toNat < 2^63
  · have h : ¬(x.toNat : Int) < 0 := by omega
    simp [splitAt, pos, ofWord, h, pack_spec]
  · have neg : (x.toNat : Int) - 2^64 < 0 := by omega
    have mag : ((x.toNat : Int) - 2^64).natAbs = (0 - x).toNat := by
      rw [UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl]; omega
    simp only [splitAt, pos, ↓reduceIte, neg, decide_true, mag]
    exact (pack_spec p false _ 1 0 Nat.zero_lt_one).negated

/-- A strict typed cast converts the smaller unsigned encoding of the
    sign-extended input and its modular negative, then restores the sign. -/
theorem signed_select_spec (p : Precision) (x : UInt64) :
    let y := ofWord p (if x < 0 - x then x else 0 - x)
    IntegerBits p (integer x) (if 0x8000000000000000 ≤ x then negate p y else y) := by
  have top := x.toNat_lt
  have mag : (if x < 0 - x then x else 0 - x) =
      (if x < 0x8000000000000000 then x else 0 - x) := by
    simp only [UInt64.lt_iff_toNat_lt]
    change (if x.toNat < (0 - x).toNat then x else 0 - x) =
      (if x.toNat < 2^63 then x else 0 - x)
    split <;> split <;> try rfl
    all_goals apply UInt64.toNat_inj.mp
    all_goals simp only [UInt64.toNat_sub, show (0 : UInt64).toNat = 0 from rfl] at *; omega
  have neg : 0x8000000000000000 ≤ x ↔ ¬ x < 0x8000000000000000 := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega
  rw [mag]
  by_cases pos : x < 0x8000000000000000 <;>
    simpa only [signedConvert, neg, pos, not_true, not_false_eq_true, ↓reduceIte] using signedConvert_spec p x

theorem signedConvert_iff (p : Precision) (x : UInt64) {raw : Raw p} :
    signedConvert p x = raw ↔ IntegerBits p (integer x) raw := by
  have h := signedConvert_spec p x
  exact ⟨fun eq => eq ▸ h, fun v => Rounded.unique h Nat.zero_lt_one v⟩

theorem signedConvert_zero (p : Precision) : signedConvert p 0 = zero p false := rfl

theorem IntegerBits.normal (rounded : IntegerBits p x raw) (nonzero : x ≠ 0) (fits : x.natAbs < 2^64) :
    0 < (unpack p raw).exponent ∧ (unpack p raw).exponent < p.special := by
  have positive : 0 < x.natAbs := by omega
  have high : 64 < p.bias := by cases p <;> decide
  have nbits : x.natAbs.log2 < 64 := (Nat.log2_lt (by omega)).mpr fits
  have special := special_bias p
  unfold IntegerBits Rounded at rounded
  generalize unpack p raw = fields at rounded ⊢
  cases rounded with
  | zero => omega
  | positive _ g near boundary =>
    have k := g.unique (nat_grid p 0 positive)
    cases boundary <;> dsimp only <;> omega

theorem signedConvert_normal (p : Precision) (x : UInt64) (nonzero : x ≠ 0) :
    0 < (unpack p (signedConvert p x)).exponent ∧ (unpack p (signedConvert p x)).exponent < p.special := by
  have top := x.toNat_lt
  have low : x.toNat ≠ 0 := fun h => nonzero (UInt64.toNat_inj.mp h)
  apply (signedConvert_spec p x).normal <;> rw [integer_eq] <;> split <;> omega

theorem signedConvert_exact (p : Precision) (x : UInt64) (small : (integer x).natAbs < 2 * p.unit) :
    ∃ m k, decode p (signedConvert p x) = .finite (decide (integer x < 0)) m k ∧
      (integer x).natAbs * 2 ^ (-k).toNat = m * 2 ^ k.toNat := by
  have raw := (pack_iff Nat.zero_lt_one).mpr (signedConvert_spec p x)
  rw [← raw]
  exact decode_pack_small_nat p _ small

end ViveProofs.Arithmetic.Floating
