-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Word

/-!
# Integer comparison keys and pairwise ordering

The comparison key reflects negative magnitudes, with a choice of
whether to rank the two zeros separately. For a single comparison,
the sign of the right operand determines one XOR mask for both
inputs. The mask yields the same relative order as distinct ranks.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision Raw Number)
open Floating (Fields Valid magnitude significand)

variable {p : Precision} {v w : Fields}
open Floating (encoding signWeight)
open Vive.Compiler.Correspondence.Conversion.Order
open Conversion.Scaling (natural mask mask_of)
open Vive.Compiler.Correspondence.Lexical (Term Test)

variable {env : Vive.Compiler.Correspondence.Lexical.Inputs} {x y : Term}

theorem sign_test (h : Valid p v) : encoding p v < signWeight p ↔ v.negative = false := by
  have bound := magnitude_lt h
  rw [whole]
  cases v.negative <;> simp [bound]

theorem positive (h : Valid p v) (nonneg : v.negative = false) :
    encoding p v ^^^ signWeight p = signWeight p + magnitude p v := by
  simp only [whole, nonneg, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  exact xor_sign (magnitude_lt h)

theorem complemented (h : Valid p v) (neg : v.negative = true) :
    encoding p v ^^^ ceiling p = signWeight p - magnitude p v - 1 := by
  rw [ceiling, xor_mask (Floating.encoding_lt h), whole, if_pos neg, double_width]
  omega

theorem nan_test (h : Valid p v) : p.special*p.unit < magnitude p v ↔ nan p v := Floating.magnitude_nan h

theorem reverse_lt (x y pos neg : Term) :
    natural env (Term.choose (Test.ofCmp .le y x) neg pos) = natural env (Terms.lt x y pos neg) := by
  unfold natural Terms.lt
  rw [Term.eval_choose,Term.eval_choose]
  change (if (y.eval env).toNat ≤ (x.eval env).toNat then neg.eval env else pos.eval env).toNat =
    (if (x.eval env).toNat < (y.eval env).toNat then pos.eval env else neg.eval env).toNat
  simp only [← Nat.not_lt,ite_not]

theorem compare_key (h : Valid p v) (eq : natural env x = encoding p v) (u d : Term) :
    natural env (Terms.compareKey p x u d) = key p (decide (natural env d ≠ 0)) v (natural env u) := by
  simp only [Terms.compareKey, reverse_lt, lt_term, inf_eval, mag_source h eq, nan_test h, key,
    xor_eval, sign_eval, eq, sign_test h]
  split
  · rfl
  cases sign : v.negative
  · simp [index, sign, positive h sign]
  · simp [index, sign, negative h eq sign]

theorem ordered_key (h : Valid p v) (eq : natural env x = encoding p v) (u : Term) :
    natural env (Terms.orderedKey p x u) = key p false v (natural env u) :=
  compare_key h eq u (.lit 0)

theorem rank_eval (h : Valid p v) (eq : natural env x = encoding p v) :
    natural env (Terms.rank p x) = index p true v := by
  simp only [Terms.rank, xor_eval, lt_term, sign_eval, mask_eval, eq, sign_test h]
  cases sign : v.negative
  · simp [index, sign, positive h sign]
  · simp [index, sign, complemented h sign]

theorem unrank_eval (p : Precision) (x : Term) :
    natural env (Terms.unrank p (Terms.bits p x)) =
      let n := natural env x % 2^p.width
      if n < signWeight p then ceiling p - n else n - signWeight p := by
  simp only [Terms.unrank, xor_eval, lt_term, sign_eval, mask_eval, bits_eval]
  let n := natural env x % 2^p.width
  have fit : n < 2^p.width := Nat.mod_lt _ (Nat.two_pow_pos _)
  split
  · exact xor_mask fit
  · have width := double_width p
    have low : n - signWeight p < signWeight p := by omega
    have flipped : (n - signWeight p) ^^^ signWeight p = n := by
      exact (xor_sign low).trans (by unfold signWeight at *; omega)
    simpa [Nat.xor_assoc] using congrArg (· ^^^ signWeight p) flipped.symm

theorem number_key (h : Valid p v) (eq : natural env x = encoding p v) (u : Term) :
    natural env (Terms.numberKey p x u) = key p true v (natural env u) := by
  have bits : natural env (Terms.bits p x) = encoding p v := by
    rw [bits_eval, eq, Nat.mod_eq_of_lt (Floating.encoding_lt h)]
  exact compare_key h bits u (.lit 1)

private theorem flip_eval (h : Valid p w) (yval : natural env y = encoding p w) :
    natural env (Terms.flip p y) % 2^p.width = if w.negative then ceiling p else signWeight p := by
  have bit : natural env (.bin .shr (.bin .band y (Terms.sign p)) (.lit (p.width - 1).toUInt64)) =
      if w.negative then 1 else 0 := by
    have top : natural env (.lit (p.width - 1).toUInt64) = p.width - 1 := by cases p <;> rfl
    have take : natural env (.bin .band y (Terms.sign p)) = encoding p w &&& signWeight p := by
      rw [← yval, ← sign_eval (env := env) p]
      exact UInt64.toNat_and ..
    rw [Conversion.Scaling.divide take top (by cases p <;> decide), Nat.and_div_two_pow]
    change encoding p w / signWeight p &&& (signWeight p / signWeight p) = _
    have pos : 0 < signWeight p := Nat.two_pow_pos _
    rw [whole, Nat.div_self pos]
    cases w.negative <;> simp [Nat.add_div_left _ pos, Nat.div_eq_of_lt (magnitude_lt h)]
  have sub (a b : Term) : natural env (.bin .sub a b) =
      (2^64 - natural env b + natural env a) % 2^64 := UInt64.toNat_sub ..
  have bor (a b : Term) : natural env (.bin .bor a b) = natural env a ||| natural env b := UInt64.toNat_or ..
  simp only [Terms.flip, bor, sub, bit, sign_eval, show natural env (.lit 0) = 0 from rfl]
  cases p <;> cases w.negative <;> decide

private theorem flipped (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w) (upper : Bool) :
    natural env (Terms.flipped p upper (Terms.flip p y) x) =
      let k := encoding p v ^^^ (if w.negative then ceiling p else signWeight p)
      if upper then ceiling p - k else k := by
  have fit := Floating.encoding_lt h
  have full : ceiling p < 2^p.width := by cases p <;> decide
  have mask : (if w.negative then ceiling p else signWeight p) < 2^p.width := by
    rw [← flip_eval t b]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  cases upper <;> simp only [Terms.flipped, Bool.false_eq_true, ↓reduceIte, bits_eval,
    xor_eval, Nat.xor_mod_two_pow, mask_eval, flip_eval t b, a, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt full]
  rw [← Nat.xor_assoc]
  exact xor_mask (Nat.xor_lt_two_pow fit mask)

private theorem xor_weight (h : Valid p v) :
    encoding p v ^^^ signWeight p =
      if v.negative then magnitude p v else signWeight p + magnitude p v := by
  cases sign : v.negative
  · exact positive h sign
  simp only [whole, sign, ↓reduceIte]
  have add : magnitude p v ^^^ signWeight p = signWeight p + magnitude p v := xor_sign (magnitude_lt h)
  rw [← add, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Using the right operand's sign for both masks preserves the relative
    rank. Complementing the mask reverses that order. -/
theorem flipped_lt (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w) (upper : Bool) :
    natural env (Terms.flipped p upper (Terms.flip p y) x) <
      natural env (Terms.flipped p upper (Terms.flip p y) y) ↔
    if upper then index p true w < index p true v else index p true v < index p true w := by
  rw [flipped h t a b, flipped t t b b]
  have vx := magnitude_lt h
  have vy := magnitude_lt t
  cases right : w.negative <;>
    simp only [Bool.false_eq_true, ↓reduceIte, xor_weight h, xor_weight t, ceiling,
      xor_mask (Floating.encoding_lt h), xor_mask (Floating.encoding_lt t)]
  all_goals
    simp only [index, whole, double_width, right, Bool.false_eq_true, ↓reduceIte]
    cases v.negative <;> cases upper <;> simp <;> omega

end ViveProofs.Arithmetic.Order
