-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Unsigned
import ViveProofs.Arithmetic.Floating.Unsigned

/-!
# Why the checked shifts of the unsigned conversion succeed

In the integral binades the left shift has a count from 0 through
11, and the exact scaled significand lies below 2⁶⁴. In the
fractional binades the right shift has a count from 1 through 52,
and its input can safely subtract the upward rounding offset.
The resulting quotient plus that offset fits even in 53 bits.

`integral_eval` and `fractional_eval` account for every guard in
the recovered trees, including the comparison against the shifted
largest word and the overflow check after the final addition.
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

abbrev natural (env : Vive.Compiler.Correspondence.Lexical.Inputs) (x : Term) := (x.eval env).toNat

theorem minus (hx : natural env x = a) (hy : natural env y = b) (enough : b ≤ a) :
    natural env (.bin .sub x y) = a - b := by
  change (x.eval env - y.eval env).toNat = _
  have hi := (x.eval env).toNat_lt
  rw [UInt64.toNat_sub]
  unfold natural at hx hy
  omega

theorem plus (hx : natural env x = a) (hy : natural env y = b) (fits : a+b < 2^64) :
    natural env (.bin .add x y) = a + b := by
  change (x.eval env + y.eval env).toNat = _
  rw [UInt64.toNat_add]
  unfold natural at hx hy
  omega

theorem divide (hx : natural env x = a) (hy : natural env y = b) (valid : b < 64) :
    natural env (.bin .shr x y) = a / 2^b := by
  change ((x.eval env) >>> (y.eval env % 64)).toNat = _
  unfold natural at hx hy
  simp [UInt64.toNat_shiftRight, UInt64.toNat_mod, Nat.shiftRight_eq_div_pow, hx, hy, Nat.mod_eq_of_lt valid]

theorem times (hx : natural env x = a) (hy : natural env y = b) (valid : b < 64) (fits : a*2^b < 2^64) :
    natural env (.bin .shl x y) = a * 2^b := by
  change ((x.eval env) <<< (y.eval env % 64)).toNat = _
  unfold natural at hx hy
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_mod, Nat.shiftLeft_eq, hx, hy,
    Nat.mod_eq_of_lt valid, Nat.mod_eq_of_lt fits]

theorem emitted (eq : natural env x = a) : (emit x).eval env = some (.word a.toUInt64) := by
  subst a
  simp [emit, Tree.eval, Expression.eval, natural]

theorem le (x y : Term) : (Test.ofCmp .le x y).holds env ↔ natural env x ≤ natural env y := Iff.rfl

theorem guard_le (hx : natural env x = a) (hy : natural env y = b) (h : a ≤ b) :
    (require .le x y tree).eval env = tree.eval env := by
  simp only [require, Tree.eval, le, hx, hy, h, ↓reduceIte]

theorem increment_offset (up : Bool) : natural env (.lit (increment up)) = offset up := by cases up <;> rfl

theorem integral_eval (valid : Valid .binary64 v) (low : 1075 ≤ v.exponent) (high : v.exponent < 1087)
    (he : natural env e = v.exponent) (hm : natural env m = mag v) :
    (integral e m).eval env = some (.word (whole v).toUInt64) := by
  let step := Term.bin .sub e (.lit 1075)
  let cap := Term.bin .shr (.lit 0xffffffffffffffff) step
  have bias : natural env (.lit 1075) = 1075 := rfl
  have last : natural env (.lit 63) = 63 := rfl
  have max : natural env (.lit 0xffffffffffffffff) = 2^64 - 1 := rfl
  have count : natural env step = v.exponent - 1075 := minus he bias low
  have width : v.exponent - 1075 < 64 := by omega
  have fit := whole_bound valid low high
  have check : natural env cap = (2^64-1) / 2^(v.exponent - 1075) := divide max count width
  have allowed : mag v ≤ (2^64-1) / 2^(v.exponent - 1075) := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    change whole v ≤ 2^64 - 1
    omega
  unfold integral
  rw [guard_le bias he low, guard_le count last (by omega), guard_le hm check allowed]
  exact emitted (times hm count width fit)

theorem fractional_eval (up : Bool) (valid : Valid .binary64 v) (low : 1023 ≤ v.exponent) (high : v.exponent < 1075)
    (he : natural env e = v.exponent) (hm : natural env m = mag v) :
    (fractional (.lit (increment up)) e m).eval env = some (.word (fraction up v).toUInt64) := by
  let delta := Term.lit (increment up)
  let step := Term.bin .sub (.lit 1075) e
  let n := Term.bin .sub m delta
  let base := Term.bin .shr n step
  let sum := Term.bin .add base delta
  have bias : natural env (.lit 1075) = 1075 := rfl
  have last : natural env (.lit 63) = 63 := rfl
  have inc : natural env delta = offset up := increment_offset up
  have count : natural env step = 1075 - v.exponent := minus bias he (by omega)
  have width : 1075 - v.exponent < 64 := by omega
  have enough : offset up ≤ mag v := by
    have min := mag_low (v := v) (by omega)
    have one := offset_le up
    omega
  have arg : natural env n = mag v - offset up := minus hm inc enough
  have floor : natural env base = (mag v-offset up) / 2^(1075-v.exponent) := divide arg count width
  have fit : fraction up v < 2^64 := by
    have smaller := fraction_bound (up := up) valid (by omega)
    omega
  have rounded : natural env sum = fraction up v := plus floor inc fit
  have added : (mag v-offset up) / 2^(1075-v.exponent) ≤ fraction up v := Nat.le_add_right ..
  unfold fractional
  rw [guard_le inc hm enough, guard_le he bias (by omega), guard_le count last (by omega),
    guard_le floor rounded added]
  exact emitted rounded

end Scaling

end ViveProofs.Arithmetic.Conversion
