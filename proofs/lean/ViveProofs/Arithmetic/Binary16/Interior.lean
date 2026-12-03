-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.NarrowInput

/-!
# The normal and subnormal formulas evaluate on the stated grid

In the normal range the subtracted bias contributes an even
multiple of the rounding divisor, so the retained parity can be
read from the original magnitude. The rounded pattern is the
exponent base in units of 1024 plus one rounded significand.

Between the zero midpoint and the smallest normal, the original
input has a leading bit. The restored significand and variable
count implement the fixed binary16 subnormal grid. The count is
at most 53, including for binary64, and all intermediate sums fit
in the carrier word.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields roundBits)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion.Binary16
open Conversion.Scaling (natural times divide plus minus mask mask_of bit join join_rev)

variable {p : Precision} {v : Fields}
variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {s m : Term}

theorem offset_value (h : firstNormal p ≤ v.exponent) :
    Floating.magnitude p v = (firstNormal p - 1) * p.unit +
      ((v.exponent - firstNormal p)*p.unit + Floating.significand p v) := by
  have lo := first_pos p
  rw [Floating.magnitude, Floating.significand, if_neg (by omega)]
  have head : v.exponent = (firstNormal p - 1) + (v.exponent-firstNormal p) + 1 := by omega
  have equal := congrArg (fun n => n*p.unit) head
  simp only [Nat.add_mul, Nat.one_mul] at equal
  omega

private theorem unit_scale (p : Precision) (e : Nat) : e*p.unit = 2^trim p * (e*1024) := by
  rw [unit_eq]
  ac_rfl

private theorem parity (p : Precision) (e n : Nat) :
    (e*p.unit + n) / 2^trim p % 2 = n / 2^trim p % 2 := by
  rw [unit_scale, Nat.mul_add_div (Nat.two_pow_pos _)]
  omega

theorem normal_result (h : Floating.Valid p v) (hm : natural env m = Floating.magnitude p v)
    (low : firstNormal p ≤ v.exponent) :
    natural env (Narrow.normal p m) = (v.exponent - firstNormal p)*1024 + rounded p v := by
  let sig := Floating.significand p v
  let n := (v.exponent - firstNormal p)*p.unit + sig
  let b := (firstNormal p - 1)*p.unit
  have mag : Floating.magnitude p v = b + n := offset_value low
  have sub : natural env (.bin .sub m (Narrow.offset p 15)) = n := by
    have base : natural env (Narrow.offset p 15) = b := normal_base p
    rw [minus hm base (by omega)]
    omega
  have keep : natural env m / 2^trim p % 2 = n / 2^trim p % 2 := by
    rw [hm, mag]
    exact parity p _ n
  have fit := magnitude_limit h
  rw [Narrow.normal, round_eval sub (by omega) (count_eval p) (trim_pos p) (count_lt p) keep]
  unfold n rounded
  rw [unit_scale, Floating.roundBits_translate (trim_pos p) (by omega), normal_places low]

theorem tiny_count (h : Floating.Valid p v) (hm : natural env m = Floating.magnitude p v)
    (lo : firstTie p ≤ v.exponent) (hi : v.exponent < firstNormal p) :
    natural env (Narrow.gap p m) = places p v := by
  let b := Term.bin .sub (.bin .add (Narrow.bias p) (Narrow.fraction p)) (.lit 24)
  have base : natural env b = trim p + firstNormal p := by
    simp only [b, natural, Narrow.bias, Narrow.fraction, Term.eval]
    cases p <;> rfl
  have head : natural env (.bin .shr m (Narrow.fraction p)) = v.exponent := by
    rw [divide hm (fraction_eval p) (by have := fraction_lt p; omega)]
    exact Floating.head_div h
  have step := minus base head (by omega)
  change natural env (Narrow.gap p m) = _ at step
  rw [step]
  have first := tie_pos p
  unfold places
  omega

theorem tiny_sig (h : Floating.Valid p v) (hm : natural env m = Floating.magnitude p v)
    (pos : v.exponent ≠ 0) : natural env (Narrow.significand p m) = Floating.significand p v := by
  let u := Narrow.weight (Narrow.fraction p)
  have unit : natural env u = p.unit := power_eval (fraction_eval p) (by have := fraction_lt p; omega)
  have prev : natural env (Narrow.previous u) = 2^p.fractionBits-1 := previous_eval unit (Nat.two_pow_pos _)
  have f : natural env (.bin .band m (Narrow.previous u)) = v.fraction := by
    rw [mask_of prev, hm]
    change (v.exponent * p.unit + v.fraction) % p.unit = _
    simp [Nat.mod_eq_of_lt h.2]
  have got := join_rev unit f (n := p.fractionBits) (Nat.mod_self _) h.2
  rw [Floating.significand, if_neg pos]
  exact got

theorem tiny_result (h : Floating.Valid p v) (hm : natural env m = Floating.magnitude p v)
    (lo : firstTie p ≤ v.exponent) (hi : v.exponent < firstNormal p) :
    natural env (Narrow.tiny p m) = rounded p v := by
  have above := tie_pos p
  have value := tiny_sig h hm (by omega)
  have small := Nat.lt_of_lt_of_le (sig_bound h) (fraction_limit p)
  have step := tiny_count h hm lo hi
  have width : places p v < 64 := by
    have t := places_eq p
    have first := first_eq p
    have width := fraction_lt p
    unfold places
    omega
  exact round_eval value small step (places_pos ..) width (by rw [value])

theorem joined_result (h : Floating.Valid p v) (hs : natural env s = sign16 v) (finite : v.exponent ≤ lastNormal p)
    (low : natural env m = (v.exponent - firstNormal p)*1024 + rounded p v) :
    natural env (.bin .bor s m) = pattern16 (target p raw v) := by
  have top := last_eq p
  have q := rounded_le h
  rw [join hs low (sign16_aligned v) (by omega), target_finite raw finite]
  change _ = sign16 v + ((v.exponent-firstNormal p)+rounded p v / 1024)*1024 + rounded p v % 1024
  omega

end ViveProofs.Arithmetic.Binary16
