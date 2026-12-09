-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Unsigned
import ViveProofs.Arithmetic.Conversion.Word
import ViveProofs.Arithmetic.Floating.Unsigned

/-!
# Checked rounding of an aligned binary64 significand

The admitted shift ranges from 0 through 63. The leading bit makes
subtraction of the rounding offset safe. The quotient computes the
original floor or ceiling, whose bound also proves the final addition
cannot overflow. This also discharges both guards in the extracted tree.
-/

namespace ViveProofs.Arithmetic.Conversion

namespace Scaling

open Vive.IEEE (Raw)
open Vive.Core Reference
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion
open Floating (Fields Valid)
open Floating.Unsigned (mag whole offset fraction mag_low offset_le whole_bound fraction_bound)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x y : Term} {v : Fields} {a b : Nat}

theorem emitted (eq : natural env x = a) : (emit x).eval env = some (.word a.toUInt64) := by
  subst a
  simp [emit, Tree.eval, Expression.eval, natural]

theorem le (x y : Term) : (Test.ofCmp .le x y).holds env ↔ natural env x ≤ natural env y := Iff.rfl

theorem guard_le (hx : natural env x = a) (hy : natural env y = b) (h : a ≤ b) :
    (require .le x y tree).eval env = tree.eval env := by
  simp only [require, Tree.eval, le, hx, hy, h, ↓reduceIte]

theorem increment_offset (up : Bool) : natural env (.lit (increment up)) = offset up := by cases up <;> rfl

theorem normalized_eval (up : Bool) (valid : Valid .binary64 v) (low : 1023 ≤ v.exponent)
    (high : v.exponent < 1087) (hm : natural env (aligned x) = mag v * 2^11)
    (count : natural env (rightShift x) = 1086 - v.exponent) :
    (normalized up x).eval env = some (.word (if 1075 ≤ v.exponent then whole v else fraction up v).toUInt64) := by
  have eq := Floating.Unsigned.aligned_quotient up low high
  have width : 1086 - v.exponent < 64 := by omega
  have enough : offset up ≤ mag v * 2^11 := by
    have := mag_low (v := v) (by omega)
    have := offset_le up
    omega
  let n := (mag v * 2^11 - offset up) / 2^(1086-v.exponent)
  have fit : n + offset up < 2^64 := by
    unfold n
    rw [eq]
    split
    · exact whole_bound valid (by assumption) high
    · have := fraction_bound (up := up) valid (by omega)
      omega
  have inc := increment_offset (env := env) up
  have floor := divide (minus hm inc enough) count width
  have rounded := plus floor inc fit
  unfold normalized
  rw [guard_le inc hm enough, guard_le floor rounded (Nat.le_add_right ..)]
  exact emitted (rounded.trans eq)

end Scaling

end ViveProofs.Arithmetic.Conversion
