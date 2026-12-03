-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Scale

/-!
# Interpreting binary64 field tests in the extracted result tree

The high bit selects the sign. A boundary word with zero fraction
separates the encodings below its exponent from the rest. In the
positive normal interval the shift by 52 extracts the biased
exponent, and masking followed by a bitwise OR reconstructs the
significand with its leading bit. Thus the entire tree including
its refusal leaves agrees with the field interpretation.
-/

namespace ViveProofs.Arithmetic.Conversion

namespace Scaling

open Vive.IEEE (Raw)
open Vive.Core Reference
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion
open Floating (Fields Valid encoding)
open Floating.Unsigned (mag whole offset fraction mag_eq mag_low mag_limit offset_le whole_bound fraction_bound)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x y : Term} {v : Fields} {a b : Nat}

private theorem components (v : Fields) :
    encoding .binary64 v = (if v.negative then 2^63 else 0) + v.exponent * 2^52 + v.fraction := rfl

theorem exponent_eval (input : natural env x = encoding .binary64 v) (pos : v.negative = false)
    (valid : Valid .binary64 v) : natural env (exponent x) = v.exponent := by
  have width : natural env (.lit 52) = 52 := rfl
  have bits := divide input width (by decide)
  have low : v.fraction < 2^52 := valid.2
  rw [exponent, bits, components, pos]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  omega

theorem significand_eval (input : natural env x = encoding .binary64 v) (normal : v.exponent ≠ 0)
    (valid : Valid .binary64 v) : natural env (significand x) = mag v := by
  have low : v.fraction < 2^52 := valid.2
  have part : (x.eval env).toNat % 2^52 = v.fraction := by
    unfold natural at input
    rw [input, components]
    split <;> omega
  change (((x.eval env) &&& 0xfffffffffffff) ||| 0x10000000000000).toNat = _
  rw [UInt64.toNat_or, UInt64.toNat_and, show (0xfffffffffffff : UInt64).toNat = 2^52-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, part, show (0x10000000000000 : UInt64).toNat = 2^52 from rfl,
    Nat.or_comm, mag_eq, if_neg normal]
  simpa only [Nat.mul_one] using (Nat.two_pow_add_eq_or_of_lt low 1).symm

theorem normalized_eval (up : Bool) (input : natural env x = encoding .binary64 v) (pos : v.negative = false)
    (valid : Valid .binary64 v) (low : 1023 ≤ v.exponent) (high : v.exponent < 1087) :
    (normalized up x).eval env = some (.word (if 1075 ≤ v.exponent then whole v else fraction up v).toUInt64) := by
  have he := exponent_eval input pos valid
  have hm := significand_eval input (by omega) valid
  simp only [normalized, Tree.eval, le, he, show natural env (.lit 1075) = 1075 from rfl]
  by_cases whole : 1075 ≤ v.exponent <;> simp only [whole, ↓reduceIte]
  · exact integral_eval valid whole high he hm
  · exact fractional_eval up valid low (by omega) he hm

private theorem sign_bit (input : natural env x = encoding .binary64 v) (valid : Valid .binary64 v) :
    (Test.ofCmp .le (.lit 0x8000000000000000) x).holds env ↔ v.negative := by
  change 2^63 ≤ natural env x ↔ _
  rw [input, components]
  have lo : v.fraction < 2^52 := valid.2
  have hi : v.exponent ≤ 2047 := valid.1
  cases v.negative <;> simp <;> omega

private theorem zero_bits (input : natural env x = encoding .binary64 v) (pos : v.negative = false) :
    (Test.ofCmp .eq x (.lit 0)).holds env ↔ v.exponent = 0 ∧ v.fraction = 0 := by
  change natural env x = 0 ↔ _
  rw [input, components, pos]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

private theorem threshold (input : natural env x = encoding .binary64 v) (valid : Valid .binary64 v)
    (limit : natural env y = (if v.negative then 2^63 else 0) + pivot * 2^52) :
    (Test.ofCmp .lt x y).holds env ↔ v.exponent < pivot := by
  change natural env x < natural env y ↔ _
  have lo : v.fraction < 2^52 := valid.2
  rw [input, components, limit]
  omega

def packed (n : Nat) := Value.word n.toUInt64

theorem unsigned_eval (up : Bool) (input : natural env (.input 0) = encoding .binary64 v) (valid : Valid .binary64 v) :
    (unsigned up).tree.eval env = (Floating.Unsigned.byExponent up v).map packed := by
  simp only [unsigned, Tree.eval, sign_bit input valid, require, Floating.Unsigned.byExponent]
  by_cases neg : v.negative <;> simp only [neg, Bool.false_eq_true, ↓reduceIte]
  · have negOne : (Test.ofCmp .lt (.input 0) (.lit 0xbff0000000000000)).holds env ↔ v.exponent < 1023 :=
      threshold input valid (by rw [if_pos neg]; rfl)
    simp only [negOne]
    split <;> rfl
  · have pos : v.negative = false := Bool.eq_false_iff.mpr neg
    have one : (Test.ofCmp .lt (.input 0) (.lit 0x3ff0000000000000)).holds env ↔ v.exponent < 1023 :=
      threshold input valid (by rw [if_neg neg]; rfl)
    have max : (Test.ofCmp .lt (.input 0) (.lit 0x43f0000000000000)).holds env ↔ v.exponent < 1087 :=
      threshold input valid (by rw [if_neg neg]; rfl)
    simp only [one, max, zero_bits input pos]
    by_cases z : v.exponent = 0 ∧ v.fraction = 0
    · simp only [if_pos z, if_pos (show v.exponent < 1087 by omega), if_pos (show v.exponent < 1023 by omega)]
      rfl
    rw [if_neg z]
    by_cases lo : v.exponent < 1023
    · simp only [if_pos lo, if_pos (show v.exponent < 1087 by omega), if_neg z]
      exact emitted (increment_offset up)
    by_cases hi : v.exponent < 1087
    · simp only [if_neg lo, if_pos hi]
      rw [normalized_eval up input pos valid (by omega) hi]
      split <;> rfl
    · simp only [if_neg lo, if_neg hi]
      rfl

end Scaling

end ViveProofs.Arithmetic.Conversion
