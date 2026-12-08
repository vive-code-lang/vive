-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Order
import ViveProofs.Arithmetic.Order.Key
import ViveProofs.Arithmetic.Conversion.Word

/-!
# Word operations for IEEE comparison keys

The sign and mask constants are exact at both widths. The carrier
is truncated to its low source bits. Extracting the lower magnitude
of these bits gives the stored exponent and fraction in order. For
the two reflected keys, XOR with the sign weight sets its bit on
a positive magnitude, XOR with the width mask complements all
those bits, and masked modular negation reflects a negative about
zero. The zero test is exact for the union of two magnitudes.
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

theorem mask_eval (p : Precision) : natural env (Terms.mask p) = ceiling p := by cases p <;> rfl
theorem sign_eval (p : Precision) : natural env (Terms.sign p) = signWeight p := by cases p <;> rfl
theorem inf_eval (p : Precision) : natural env (Terms.infinity p) = p.special*p.unit := by cases p <;> rfl
theorem nan_eval (p : Precision) : natural env (Terms.nan p) = (Vive.IEEE.quietNaN p).toNat := by cases p <;> rfl

theorem lt_term (x y a b : Term) :
    natural env (Terms.lt x y a b) = if natural env x < natural env y then natural env a else natural env b := by
  unfold natural Terms.lt
  rw [Term.eval_choose]
  change (if (x.eval env).toNat < (y.eval env).toNat then a.eval env else b.eval env).toNat = _
  split <;> rfl

theorem eq_term (x y a b : Term) :
    natural env (Terms.eq x y a b) = if natural env x = natural env y then natural env a else natural env b := by
  unfold natural Terms.eq
  rw [Term.eval_choose]
  change (if (x.eval env).toNat = (y.eval env).toNat then a.eval env else b.eval env).toNat = _
  split <;> rfl

theorem xor_eval (x y : Term) : natural env (.bin .xor x y) = natural env x ^^^ natural env y := UInt64.toNat_xor ..

theorem bits_eval (p : Precision) (x : Term) : natural env (Terms.bits p x) = natural env x % 2^p.width :=
  mask_of (mask_eval p)

theorem source_eval (p : Precision) (x : Term) : natural env (Terms.bits p x) =
    encoding p (Floating.unpack p (Floating.input p (x.eval env))) := by
  rw [bits_eval, ← Floating.encoded_nat (Floating.unpack_valid ..), Floating.encode_unpack]
  rfl

theorem mag_eval (p : Precision) (x : Term) : natural env (Terms.magnitude p x) = natural env x % signWeight p := by
  have cut := Conversion.Scaling.minus (sign_eval (env := env) p) (show natural env (.lit 1) = 1 from rfl)
    (Nat.two_pow_pos _)
  exact mask_of cut

theorem mod_sign (h : Valid p v) : encoding p v % signWeight p = magnitude p v := by
  rw [whole]
  split <;> simp [Nat.mod_eq_of_lt (magnitude_lt h)]

theorem mag_source (h : Valid p v) (eq : natural env x = encoding p v) :
    natural env (Terms.magnitude p x) = magnitude p v := by rw [mag_eval, eq, mod_sign h]

theorem xor_sign {a n : Nat} (small : a < 2^n) : a ^^^ (2^n) = 2^n + a := by
  rw [← Nat.mod_add_div (a ^^^ 2^n) (2^n), Nat.xor_mod_two_pow, Nat.xor_div_two_pow]
  simp [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, Nat.div_self (Nat.two_pow_pos _), Nat.add_comm]

theorem xor_mask {a n : Nat} (small : a < 2^n) : a ^^^ (2^n-1) = 2^n-1-a := by
  rw [show 2^n-1-a = 2^n-(a+1) by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ small]
  by_cases low : i < n
  · simp [low]
  · have power : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [low, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small power)]

theorem or_zero {a b : Nat} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have l := Nat.left_le_or (n := a) (m := b)
    have r := Nat.left_le_or (n := b) (m := a)
    rw [Nat.or_comm] at r
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem bor_eq (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.magnitude p (.bin .bor x y)) = 0 ↔ magnitude p v = 0 ∧ magnitude p w = 0 := by
  have union : natural env (.bin .bor x y) = natural env x ||| natural env y := UInt64.toNat_or ..
  rw [mag_eval, union, a, b, show (encoding p v ||| encoding p w) % signWeight p =
    (encoding p v % signWeight p) ||| (encoding p w % signWeight p) from Nat.or_mod_two_pow, mod_sign h, mod_sign t, or_zero]

theorem negative (h : Valid p v) (eq : natural env x = encoding p v) (neg : v.negative = true) (d : Term) :
    natural env (Terms.bits p (.bin .sub (.bin .sub (.lit 0) x) (Terms.eq d (.lit 0) (.lit 0) (.lit 1)))) =
      signWeight p - magnitude p v - (if natural env d = 0 then 0 else 1) := by
  have sub (a b : Term) : natural env (.bin .sub a b) = (2^64 - natural env b + natural env a) % 2^64 :=
    UInt64.toNat_sub ..
  rw [bits_eval, sub, sub, eq_term, eq, whole, if_pos neg]
  have small := magnitude_lt h
  simp only [show natural env (.lit 0) = 0 from rfl, show natural env (.lit 1) = 1 from rfl]
  cases p <;> simp only [signWeight, Precision.width, Precision.exponentBits, Precision.fractionBits] at small ⊢ <;>
    split <;> omega

end ViveProofs.Arithmetic.Order
