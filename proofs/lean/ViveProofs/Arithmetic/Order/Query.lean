-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Helpers
import ViveProofs.Arithmetic.Order.Select

/-!
# The five authored selections implement numerical IEEE order

The equality term tests the raw bits and the two zero magnitudes.
Its same-pattern test excludes NaNs. Less-than and less-or-equal
use opposite unordered sentinels. Minimum and maximum use a
common mask for the order test and a canonical result when
both operands are unordered. `formula_eval` covers every choice at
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

/-- The two bit-valued words used for equality in ordinary typed comparisons. -/
def equalityFlags (x y low inf : Term) : Term × Term :=
  let mag := Term.bin .band x low
  let both := Term.bin .band (.bin .bor x y) low
  let unordered := Terms.lt inf mag (.lit 1) (.lit 0)
  let same := Terms.eq x y (.lit 1) (.lit 0)
  let zeros := Terms.eq both (.lit 0) (.lit 1) (.lit 0)
  (unordered,.bin .bor same zeros)

private theorem union_eval (a b : Term) : natural env (.bin .bor a b) = natural env a ||| natural env b := UInt64.toNat_or ..

theorem equality_flags {low inf : Term} (h : Valid p v) (t : Valid p w)
    (a : natural env x = encoding p v) (b : natural env y = encoding p w)
    (mask : low.eval env = (Terms.sign p).eval env - 1) (infinity : natural env inf = p.special*p.unit) :
    natural env (equalityFlags x y low inf).1 < natural env (equalityFlags x y low inf).2 ↔ Equal (atFields p v) (atFields p w) := by
  have mag (z : Term) : natural env (.bin .band z low) = natural env (Terms.magnitude p z) := by
    change ((z.eval env) &&& low.eval env).toNat = _
    rw [mask]
    rfl
  simp only [equalityFlags,union_eval,eq_term,lt_term,infinity,mag,mag_source h a,bor_eq h t a b,nan_test h,
    a,b,zero_term,one_term,pattern_eq h t]
  by_cases invalid : nan p v
  · have nz : magnitude p v ≠ 0 := by have high := (nan_test h).mpr invalid; omega
    by_cases eq : encoding p v = encoding p w <;> simp [invalid,nz,eq]
  by_cases eq : encoding p v = encoding p w <;>
    by_cases zero : magnitude p v = 0 ∧ magnitude p w = 0 <;> simp [invalid,eq,zero]

theorem before_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.before p false x y) = value p v w .lt := by
  change natural env (Terms.lt _ _ (.lit 1) (.lit 0)) = _
  simp only [lt_term, ordered_key h a, ordered_key t b,
    mask_eval, zero_term, one_term, key_lt h t, value]

theorem atMost_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w) :
    natural env (Terms.before p true x y) = value p v w .le := by
  simp only [Terms.before, ↓reduceIte, reverse_lt, lt_term, ordered_key h a, ordered_key t b,
    mask_eval, zero_term, one_term, value, ← key_le h t, ← Nat.not_lt, ite_not]

theorem extremum_eval (h : Valid p v) (t : Valid p w) (a : natural env x = encoding p v) (b : natural env y = encoding p w)
    (upper : Bool) : natural env (Terms.extremum p upper x y) = pick p upper v w := by
  simp only [Terms.extremum, lt_term, inf_eval, mag_source h a, mag_source t b,
    nan_test h, nan_test t, nan_eval, pick, unordered h, unordered t, a, b]
  by_cases left : nan p v
  · simp [left]
  by_cases right : nan p w
  · simp [left, right]
  simp only [left, right, ↓reduceIte, flipped_lt h t a b, extrema_lt h t left right,
    extrema_lt t h right left]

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
