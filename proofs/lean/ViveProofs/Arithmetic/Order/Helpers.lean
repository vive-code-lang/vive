-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Word

/-!
# The two private key helpers computed by the selected source

The first helper uses masked modular subtraction on the negative
half of the bit patterns. The second uses one's complement on that
half. Both return the provided sentinel exactly on a NaN. These
identities connect the recovered lexical terms to the integer keys
whose order was derived from exact dyadic values.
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

private theorem negative_first (x y pos neg : Term) :
    natural env (Term.choose (Test.ofCmp .le y x) neg pos) = natural env (Terms.lt x y pos neg) := by
  unfold natural Terms.lt
  rw [Term.eval_choose,Term.eval_choose]
  change (if (y.eval env).toNat ≤ (x.eval env).toNat then neg.eval env else pos.eval env).toNat =
    (if (x.eval env).toNat < (y.eval env).toNat then pos.eval env else neg.eval env).toNat
  simp only [← Nat.not_lt,ite_not]

theorem compare_key (h : Valid p v) (eq : natural env x = encoding p v) (u d : Term) :
    natural env (Terms.compareKey p x u d) = key p (decide (natural env d ≠ 0)) v (natural env u) := by
  simp only [Terms.compareKey, negative_first, lt_term, inf_eval, mag_source h eq, nan_test h, key,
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

end ViveProofs.Arithmetic.Order
