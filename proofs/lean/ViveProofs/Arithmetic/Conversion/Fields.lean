-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Scale
import ViveProofs.Arithmetic.Floating.Observation

/-!
# Interpreting binary64 field tests in the extracted result tree

Comparisons with the encodings of 1 and 2⁶⁴ select exactly the
exponents for which the right shift fits. Left alignment discards
the exponent and sets the leading bit. The remaining sign-flipped
comparison accepts only negative encodings of magnitude below one.
-/

namespace ViveProofs.Arithmetic.Conversion

namespace Scaling

open Vive.IEEE (Raw)
open Vive.Core Reference
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion
open Floating (Fields Valid encoding)
open Floating.Unsigned (mag mag_eq)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x : Term} {v : Fields}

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

theorem aligned_eval (input : natural env x = encoding .binary64 v) (normal : v.exponent ≠ 0)
    (valid : Valid .binary64 v) : natural env (aligned x) = mag v * 2^11 := by
  let shifted := Term.bin .shl x (.bin .sub (.lit 63) (.lit 52))
  have moved : natural env shifted = (natural env x * 2^11) % 2^64 := by
    change ((x.eval env) <<< ((63 - 52) % 64)).toNat = _
    rw [show (63 : UInt64) - 52 = 11 by decide]
    simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, natural]
  have frac : v.fraction < 2^52 := valid.2
  unfold aligned
  rw [setBit (show (0x8000000000000000 : UInt64).toNat = 2^63 from rfl), moved,
    input, components, mag_eq, if_neg normal]
  split <;> omega

private theorem small_input (input : natural env x = encoding .binary64 v) (valid : Valid .binary64 v) :
    (Test.ofCmp .lt x (.lit 0x3ff0000000000000)).holds env ↔ v.negative = false ∧ v.exponent < 1023 := by
  change natural env x < 1023 * 2^52 ↔ _
  rw [input, components]
  have frac : v.fraction < 2^52 := valid.2
  cases v.negative <;> simp <;> omega

private theorem small_negative (input : natural env x = encoding .binary64 v) (valid : Valid .binary64 v) :
    (Test.ofCmp .lt (.bin .xor x (.lit 0x8000000000000000)) (.lit 0x3ff0000000000000)).holds env ↔
      v.negative ∧ v.exponent < 1023 := by
  have neg : Valid .binary64 v.negated := valid
  have flip := congrArg BitVec.toNat (Floating.negate_encode valid)
  rw [Vive.IEEE.negate, BitVec.toNat_xor, Floating.encoded_nat valid, Floating.encoded_nat neg] at flip
  have bits : natural env (.bin .xor x (.lit 0x8000000000000000)) = encoding .binary64 v.negated := by
    change (x.eval env ^^^ 0x8000000000000000).toNat = _
    rw [UInt64.toNat_xor, ← flip, ← input]
    rfl
  simpa [Floating.Fields.negated] using small_input bits neg

private theorem below_word (input : natural env x = encoding .binary64 v) (valid : Valid .binary64 v) :
    (Test.ofCmp .lt x (.lit 0x43f0000000000000)).holds env ↔ v.negative = false ∧ v.exponent < 1087 := by
  change natural env x < 1087 * 2^52 ↔ _
  rw [input, components]
  have frac : v.fraction < 2^52 := valid.2
  cases v.negative <;> simp <;> omega

private theorem zero_bits (input : natural env x = encoding .binary64 v) (pos : v.negative = false) :
    (Test.ofCmp .eq x (.lit 0)).holds env ↔ v.exponent = 0 ∧ v.fraction = 0 := by
  change natural env x = 0 ↔ _
  rw [input, components, pos]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

def packed (n : Nat) := Value.word n.toUInt64

theorem unsigned_eval (up : Bool) (input : natural env (.input 0) = encoding .binary64 v) (valid : Valid .binary64 v) :
    (unsigned up).tree.eval env = (Floating.Unsigned.byExponent up v).map packed := by
  simp only [unsigned, Tree.eval, require, small_input input valid, below_word input valid,
    small_negative input valid, Floating.Unsigned.byExponent]
  cases sign : v.negative
  · simp only [Bool.false_eq_true, true_and, false_and, ↓reduceIte, zero_bits input sign]
    by_cases lo : v.exponent < 1023
    · simp only [if_pos lo, if_pos (show v.exponent < 1087 by omega)]
      split
      · rfl
      · exact emitted (increment_offset up)
    rw [if_neg lo]
    by_cases hi : v.exponent < 1087
    · have count : natural env (rightShift (.input 0)) = 1086 - v.exponent := by
        exact minus (show natural env (.lit 1086) = 1086 from rfl) (exponent_eval input sign valid) (by omega)
      simp only [if_pos hi, if_neg lo]
      rw [normalized_eval up valid (by omega) hi (aligned_eval input (by omega) valid) count]
      split <;> rfl
    · simp only [if_neg hi]
      rfl
  · simp only [Bool.true_eq_false, true_and, false_and, ↓reduceIte]
    split <;> rfl

end Scaling

end ViveProofs.Arithmetic.Conversion
