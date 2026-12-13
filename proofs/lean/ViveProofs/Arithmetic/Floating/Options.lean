-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Agreement

/-!
# The exact set of encodings of a floating expression

If the final value comes from an invalid arithmetic operation,
possibly followed by sign reversals, every quiet NaN is allowed.
For any other result every bit is fixed. This includes directly
imported NaN patterns, whose sign can be flipped without
changing their payload, and arithmetic signed zeros. The
classification depends on the reference result and the kind
of operation which produced it.
-/

namespace ViveProofs.Arithmetic.Floating

open Vive.IEEE (Precision Raw negate)
open Vive.Compiler.Correspondence.Conversion (FloatTerm)
variable {p : Precision} {a b : Raw p} {t : FloatTerm}

def Options (variable_ : Bool) (p : Precision) (ref actual : Raw p) :=
  ref = actual ∨ (variable_ = true ∧ Quiet p ref ∧ Quiet p actual)

theorem Calculates.fixed_payload (ok : Calculates Root.permitted vars p t a) (fixed : t.variableNaN = false) :
    t.eval vars p = a := by
  induction ok with
  | pattern => rfl
  | integer r => exact (pack_iff Nat.zero_lt_one).mpr r
  | neg arg ih => rw [FloatTerm.eval, ih fixed, negate_bits]
  | convert | binary | fma | sqrt => contradiction

theorem Root.to_quiet (ref : Root.bits p x a) (valid : x.valid p) (nan : Quiet p a) (q : Quiet p b) :
    Root.permitted p x b :=
  (Root.admits ref valid).mpr (.inl ⟨nan.1,q⟩)

theorem Calculates.varied (can : t.variableNaN) (nan : Quiet p (t.eval vars p)) (desired : Quiet p b) :
    Calculates Root.permitted vars p t b := by
  induction t generalizing p b with
  | pattern | ofInt => contradiction
  | neg t ih =>
    have q : Quiet p (t.eval vars p) := by simpa only [FloatTerm.eval, negate_twice] using nan.flipped
    have arg := ih can q desired.flipped
    simpa only [← negate_bits, negate_twice] using Calculates.neg arg
  | convert src t =>
    exact .convert (calculates t src vars).allowed (Root.to_quiet (x := .known _) (convert_spec ..) (operand_valid ..) nan desired)
  | sqrt t =>
    exact .sqrt (calculates t p vars).allowed (Root.to_quiet (sqrt_spec ..) (root_valid ..) nan desired)
  | binary op x y =>
    exact .binary (calculates x p vars).allowed (calculates y p vars).allowed
      (Root.to_quiet (x := .known _) (binary_spec ..) (Exact.binary_valid (operand_valid ..) (operand_valid ..)) nan desired)
  | fma x y z =>
    exact .fma (calculates x p vars).allowed (calculates y p vars).allowed (calculates z p vars).allowed
      (Root.to_quiet (x := .known _) (fma_spec ..)
        (Exact.add_valid (Exact.mul_valid (operand_valid ..) (operand_valid ..)) (operand_valid ..)) nan desired)

theorem Calculates.options : Calculates Root.permitted vars p t a ↔ Options t.variableNaN p (t.eval vars p) a := by
  constructor
  · intro ok
    cases e : t.variableNaN
    · exact .inl (ok.fixed_payload e)
    · rcases ok.similar with eq | pair
      · exact .inl eq
      · exact .inr ⟨rfl,pair⟩
  · rintro (rfl|⟨can,nan,desired⟩)
    · exact (calculates t p vars).allowed
    · exact Calculates.varied can nan desired

end ViveProofs.Arithmetic.Floating
