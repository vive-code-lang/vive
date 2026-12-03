-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Helpers
import ViveProofs.Arithmetic.Order.Select

/-!
# The five authored selections implement numerical IEEE order

The equality term tests the raw bits and the two zero magnitudes.
Its same-pattern test excludes NaNs. Less-than and less-or-equal
use opposite unordered sentinels. Minimum and maximum use a
shared unordered sentinel in both operands and a canonical result
when both are unordered. `formula_eval` covers every choice at
both widths, including mixed signs of zero and signaling NaNs.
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

private theorem zero_term : natural env (.lit 0) = 0 := rfl
private theorem one_term : natural env (.lit 1) = 1 := rfl

theorem equal_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.equal p x y) = value p v w .eq := by
  simp only [Terms.equal, eq_term, lt_term, inf_eval, mag_source h a, nan_test h, a, b, zero_term, one_term,
    bor_eq h t a b, value, pattern_eq h t]
  by_cases eq : encoding p v = encoding p w
  · by_cases inv : nan p v
    · have nz : magnitude p v ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) ((nan_test h).mpr inv))
      simp [eq, inv, nz]
    · simp [eq, inv]
  · simp [eq]

theorem before_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.before p false x y) = value p v w .lt := by
  simp only [Terms.before, Bool.false_eq_true, ↓reduceIte, lt_term, ordered_key h a, ordered_key t b,
    mask_eval, zero_term, one_term, key_lt h t, value]

theorem atMost_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.before p true x y) = value p v w .le := by
  simp only [Terms.before, ↓reduceIte, lt_term, ordered_key h a, ordered_key t b, mask_eval,
    zero_term, one_term, value, ← key_le h t]
  split <;> split <;> omega

theorem extremum_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w)
    (upper : Bool) : natural env (Terms.extremum p upper x y) = pick p upper v w := by
  rw [← pick_keys h t]
  cases upper <;> simp only [Terms.extremum, fromKeys, sentinel, Bool.false_eq_true, ↓reduceIte, lt_term, eq_term,
    number_key h a, number_key t b, mask_eval, nan_eval, zero_term, a, b]

theorem formula_eval (op : Operation) (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.formula p x y op) = value p v w op := by
  cases op with
  | eq => exact equal_eval h t a b
  | lt => exact before_eval h t a b
  | le => exact atMost_eval h t a b
  | min => exact extremum_eval h t a b false
  | max => exact extremum_eval h t a b true

end ViveProofs.Arithmetic.Order
