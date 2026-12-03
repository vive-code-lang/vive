-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Edges
import ViveProofs.Arithmetic.Binary16.NarrowRound

/-!
# Extracting the source fields and the instantiated family thresholds

The low source-width bits of any carrier determine the input.
The sign moves to bit 15 of the destination and the magnitude
contains the full original exponent and fraction. The constants
constructed by the two source family instances equal the field
thresholds in the specification. They include the precise units of
the minimum normal and both endpoint midpoints.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields roundBits)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16
open Conversion.Scaling (natural times divide plus minus mask mask_of bit join join_rev)

variable {p : Precision} {v : Fields}
variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term}

abbrev incoming (p : Precision) (w : UInt64) := Floating.unpack p (Floating.input p w)
abbrev sign16 (v : Fields) := if v.negative then 2^15 else 0
abbrev pattern16 := Half.encoding .binary16

theorem sign16_aligned (v : Fields) : sign16 v % 2^15 = 0 := by unfold sign16; split <;> decide

theorem count_eval (p : Precision) : natural env (Narrow.shift p) = trim p := by
  simp only [natural, Narrow.shift, Narrow.fraction, Term.eval]
  cases p <;> rfl

theorem count_lt (p : Precision) : trim p < 64 := by cases p <;> decide
theorem fraction_eval (p : Precision) : natural env (Narrow.fraction p) = p.fractionBits := by
  simp only [natural, Narrow.fraction, Term.eval]
  cases p <;> rfl

theorem fraction_lt (p : Precision) : p.fractionBits < 63 := by cases p <;> decide

theorem nan_limit (p : Precision) : natural env (Narrow.infinite p) = p.special * p.unit := by
  simp only [natural, Narrow.infinite, Narrow.head, Narrow.bias, Narrow.fraction, Term.eval]
  cases p <;> rfl

theorem overflow_limit (p : Precision) : natural env (Narrow.overflow p) = lastTie p := by
  simp only [natural, Narrow.overflow, Narrow.head, Narrow.bias, Narrow.middle, Narrow.shift, Narrow.fraction, Narrow.weight, Narrow.previous, Term.eval]
  cases p <;> rfl

theorem zero_limit (p : Precision) : natural env (Narrow.offset p 25) = firstTie p * p.unit := by
  simp only [natural, Narrow.offset, Narrow.head, Narrow.bias, Narrow.fraction, Term.eval]
  cases p <;> rfl

theorem normal_limit (p : Precision) : natural env (Narrow.offset p 14) = firstNormal p * p.unit := by
  simp only [natural, Narrow.offset, Narrow.head, Narrow.bias, Narrow.fraction, Term.eval]
  cases p <;> rfl

theorem normal_base (p : Precision) : natural env (Narrow.offset p 15) = (firstNormal p - 1)*p.unit := by
  simp only [natural, Narrow.offset, Narrow.head, Narrow.bias, Narrow.fraction, Term.eval]
  cases p <;> rfl


theorem fraction_limit (p : Precision) : p.unit * 2 ≤ 2^63 := by cases p <;> decide
theorem magnitude_limit (h : Floating.Valid p v) : Floating.magnitude p v < 2^63 := by
  have many := (Floating.head_lt (k := p.special+1) h).mpr (Nat.lt_succ_of_le h.1)
  have top : (p.special+1)*p.unit ≤ 2^63 := by cases p <;> decide
  omega

theorem lower_magnitude (p : Precision) (x : Term) :
    natural env (Narrow.magnitude p x) = Floating.magnitude p (incoming p (x.eval env)) := by
  have mask : natural env (Narrow.previous (Narrow.weight (Narrow.previous (Narrow.width p)))) = 2^(p.width-1)-1 := by
    simp only [natural, Narrow.previous, Narrow.width, Narrow.weight, Term.eval]
    cases p <;> rfl
  rw [Narrow.magnitude, mask_of mask, incoming, Floating.input_magnitude]

theorem lower_sign (p : Precision) (x : Term) : natural env (Narrow.sign p x) = sign16 (incoming p (x.eval env)) := by
  have step : natural env (.bin .sub (Narrow.width p) (.lit 16)) = p.width-16 := by
    simp only [natural, Narrow.width, Term.eval]
    cases p <;> rfl
  have ok : p.width-16 < 64 := by cases p <;> decide
  have bits : (p.width-16)+15 = p.width-1 := by cases p <;> decide
  rw [Narrow.sign, bit (n := 15) rfl, divide rfl step ok, Nat.div_div_eq_div_mul, ← Nat.pow_add, bits]
  simp only [natural, sign16, incoming, Floating.input_sign, beq_iff_eq]
  split <;> omega

end ViveProofs.Arithmetic.Binary16
