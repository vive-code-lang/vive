-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Point
import Vive.IEEE.Ambient.Instruction
import ViveProofs.Arithmetic.Floating.Observation

/-!
# Ambient comparisons

The numerical order compares finite values in units of the smallest
positive subnormal. The two signed zeros are equal. A NaN makes the
pair unordered. Inequality is the only comparison that holds for
an unordered pair. A comparison result crosses the Core boundary
as zero or one, independently of the active rounding mode.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

def Test (op : Comparison) (x y : Order.Point) : Prop :=
  match op with
  | .eq => Order.Equal x y
  | .ne => ¬ Order.Equal x y
  | .lt => Order.Before x y
  | .le => Order.AtMost x y
  | .gt => Order.Before y x
  | .ge => Order.AtMost y x

instance : Decidable (Test op x y) := by unfold Test; split <;> infer_instance

def predicate (p : Precision) (op : Comparison) (x y : Raw p) : Bool :=
  let a := unpack p x
  let b := unpack p y
  let both := ¬ Order.nan p a ∧ ¬ Order.nan p b
  let u := Order.code p a
  let v := Order.code p b
  match op with
  | .eq => decide (both ∧ u = v)
  | .ne => decide (¬ (both ∧ u = v))
  | .lt => decide (both ∧ u < v)
  | .le => decide (both ∧ u ≤ v)
  | .gt => decide (both ∧ v < u)
  | .ge => decide (both ∧ v ≤ u)

theorem predicate_iff (p : Precision) (op : Comparison) (x y : Raw p) :
    predicate p op x y ↔ Test op (Order.atBits p x) (Order.atBits p y) := by
  have a := unpack_valid p x
  have b := unpack_valid p y
  cases op <;> simp only [predicate, Test, Order.at_bits, decide_eq_true_eq, Order.same a b,
    Order.less a b, Order.le a b, Order.less b a, Order.le b a, and_assoc, and_left_comm]

def compare (p : Precision) (op : Comparison) (x y : Raw p) : UInt64 :=
  if predicate p op x y then 1 else 0

theorem compare_eq (p : Precision) (op : Comparison) (x y : Raw p) :
    compare p op x y = if Test op (Order.atBits p x) (Order.atBits p y) then 1 else 0 :=
  by simp only [compare, predicate_iff]

theorem compare_unordered (h : IsNaN p x ∨ IsNaN p y) :
    compare p .ne x y = 1 ∧ compare p .eq x y = 0 ∧ compare p .lt x y = 0 ∧ compare p .le x y = 0 ∧
      compare p .gt x y = 0 ∧ compare p .ge x y = 0 := by
  have bad : ¬ (¬Order.nan p (unpack p x) ∧ ¬Order.nan p (unpack p y)) := by
    rintro ⟨a,b⟩
    exact h.elim a b
  simp [compare, predicate, bad]

theorem compare_zeros (p : Precision) (op : Comparison) (s t : Bool) :
    compare p op (zero p s) (zero p t) = if Test op (.finite 0) (.finite 0) then 1 else 0 := by
  simp [compare_eq, Order.atBits, decode_zero, Order.observe, Order.signed]

end ViveProofs.Arithmetic.Ambient
