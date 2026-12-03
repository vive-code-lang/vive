-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Select

/-!
# Numerical laws of comparisons and number extrema

An unordered operand forces all three predicates to zero. A
single unordered operand makes either extremum return the other
pattern, and two unordered operands yield a canonical NaN.
The sign of the lesser of two zeros is the disjunction of their
signs, and the greater takes the conjunction. These rules apply
equally to either input position. Both extrema are commutative
at the bit level, including signed zero and NaN cases.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision Raw Number)
open Floating (Fields Valid magnitude significand)

variable {p : Precision} {v w : Fields}
open Floating (encoding)

theorem unordered_predicates (h : Valid p v) (t : Valid p w) (bad : nan p v ∨ nan p w) :
    value p v w .eq = 0 ∧ value p v w .lt = 0 ∧ value p v w .le = 0 := by
  simp only [value, same h t, less h t, le h t]
  rcases bad with a|b
  · simp [a]
  · simp [b]

theorem pick_both_nan (x : atFields p v = .unordered) (y : atFields p w = .unordered) :
    pick p upper v w = (Vive.IEEE.quietNaN p).toNat := by rw [pick, if_pos x, if_pos y]

theorem pick_left_nan (x : atFields p v = .unordered) (y : atFields p w ≠ .unordered) :
    pick p upper v w = encoding p w := by rw [pick, if_pos x, if_neg y]

theorem pick_right_nan (x : atFields p v ≠ .unordered) (y : atFields p w = .unordered) :
    pick p upper v w = encoding p v := by rw [pick, if_neg x, if_pos y]

def zero (sign : Bool) : Fields := ⟨sign, 0, 0⟩

theorem numeric_zero (p : Precision) (sign : Bool) : atFields p (zero sign) = .finite 0 := by
  rw [finite (by change 0 < p.special; cases p <;> decide)]
  cases sign <;> rfl

theorem zero_predicates (p : Precision) (s t : Bool) :
    value p (zero s) (zero t) .eq = 1 ∧ value p (zero s) (zero t) .lt = 0 ∧ value p (zero s) (zero t) .le = 1 := by
  simp [value, AtMost, Before, Equal, numeric_zero]

theorem zero_extrema (p : Precision) (s t : Bool) :
    value p (zero s) (zero t) .min = encoding p (zero (s || t)) ∧
    value p (zero s) (zero t) .max = encoding p (zero (s && t)) := by
  simp only [value, pick, Earlier, Equal, numeric_zero, Before]
  cases s <;> cases t <;> simp [zero]

private theorem index_eq (h : Valid p v) (t : Valid p w) (eq : index p true v = index p true w) :
    encoding p v = encoding p w := by
  have x := magnitude_lt h
  have y := magnitude_lt t
  rw [whole, whole]
  unfold index at eq
  cases a : v.negative <;> cases b : w.negative <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at eq ⊢ <;> omega

theorem pick_comm (h : Valid p v) (t : Valid p w) (upper : Bool) : pick p upper v w = pick p upper w v := by
  simp only [pick, unordered h, unordered t]
  by_cases a : nan p v
  · simp [a]
  by_cases b : nan p w
  · simp [a, b]
  have f := extrema_lt h t a b
  have g := extrema_lt t h b a
  simp only [a, b, ↓reduceIte, ← f, ← g]
  rcases Nat.lt_trichotomy (index p true v) (index p true w) with lt | eq | gt
  · cases upper <;> simp [lt, Nat.not_lt.mpr (Nat.le_of_lt lt)]
  · simp [eq, index_eq h t eq]
  · cases upper <;> simp [gt, Nat.not_lt.mpr (Nat.le_of_lt gt)]

end ViveProofs.Arithmetic.Order
