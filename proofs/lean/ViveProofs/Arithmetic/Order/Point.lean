-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Units

/-!
# The numerical order of IEEE encodings

`observe` decodes a finite result as a signed integer counting
minimum subnormal units, with negative and positive infinities at
the two ends. Every NaN is unordered, including signaling NaNs.
`before_iff` and `equal_iff` identify numerical comparison on all
ordered inputs with signed order on their exponent and fraction.
The two encodings of zero have the same numerical value.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision Raw Number)
open Floating (Fields Valid magnitude significand)

variable {p : Precision} {v w : Fields}

inductive Point where
  | lower
  | finite (units : Int)
  | upper
  | unordered
  deriving Repr, DecidableEq

def observe (p : Precision) : Number → Point
  | .finite s m e => .finite (signed s (m*2^(e-minScale p).toNat))
  | .infinity s => if s then .lower else .upper
  | .nan .. => .unordered

def atBits (p : Precision) (x : Raw p) := observe p (Vive.IEEE.decode p x)
def atFields (p : Precision) (x : Fields) := observe p (Floating.value p x)

theorem at_bits (p : Precision) (x : Raw p) : atBits p x = atFields p (Floating.unpack p x) := by
  rw [atBits, Floating.decode_eq]
  rfl

def nan (p : Precision) (v : Fields) := v.exponent = p.special ∧ v.fraction ≠ 0

instance : Decidable (nan p v) := by unfold nan; infer_instance

def Before : Point → Point → Bool
  | .lower, .finite _ | .lower, .upper | .finite _, .upper => true
  | .finite x, .finite y => decide (x < y)
  | _, _ => false

abbrev Equal (x y : Point) := x ≠ .unordered ∧ y ≠ .unordered ∧ x = y
abbrev AtMost (x y : Point) := Before x y ∨ Equal x y

theorem unordered (h : Valid p v) : atFields p v = .unordered ↔ nan p v := by
  have top := h.1
  unfold atFields Floating.value nan
  split
  · simp [observe]
    omega
  split
  · simp [observe]
    split <;> simp_all
  · simp only [observe, true_iff]
    omega

theorem finite (e : v.exponent < p.special) : atFields p v = .finite (count p v) := by
  rw [atFields, Floating.value, if_pos e, observe, scale_offset]
  rfl

theorem infinite (h : Valid p v) (good : ¬ nan p v) (e : ¬v.exponent < p.special) :
    atFields p v = (if v.negative then .lower else .upper) ∧ magnitude p v = p.special*p.unit := by
  have top := h.1
  have high : v.exponent = p.special := by omega
  have zero : v.fraction = 0 := by unfold nan at good; omega
  rw [atFields, Floating.value, if_neg e, if_pos zero, magnitude, high, zero]
  exact ⟨rfl, rfl⟩

theorem before_iff (hx : Valid p v) (hy : Valid p w) (a : ¬nan p v) (b : ¬nan p w) :
    Before (atFields p v) (atFields p w) ↔ code p v < code p w := by
  have pos : 0 < p.special*p.unit := by cases p <;> decide
  by_cases x : v.exponent < p.special
  · by_cases y : w.exponent < p.special
    · rw [finite x, finite y, Before, decide_eq_true_eq]
      exact count_lt hx hy
    · obtain ⟨point, val⟩ := infinite hy b y
      have small := (Floating.head_lt hx).mpr x
      rw [finite x, point]
      unfold code signed
      cases v.negative <;> cases w.negative <;> simp [Before] <;> omega
  obtain ⟨point, val⟩ := infinite hx a x
  by_cases y : w.exponent < p.special
  · have small := (Floating.head_lt hy).mpr y
    rw [point, finite y]
    unfold code signed
    cases v.negative <;> cases w.negative <;> simp [Before] <;> omega
  obtain ⟨other, rhs⟩ := infinite hy b y
  rw [point, other]
  unfold code signed
  cases v.negative <;> cases w.negative <;> simp [Before] <;> omega

private theorem antisymm {x y : Point} (a : x ≠ .unordered) (b : y ≠ .unordered) :
    Equal x y ↔ ¬Before x y ∧ ¬Before y x := by
  cases x <;> cases y <;> simp_all [Before, Equal]
  omega

theorem equal_iff (hx : Valid p v) (hy : Valid p w) (a : ¬nan p v) (b : ¬nan p w) :
    Equal (atFields p v) (atFields p w) ↔ code p v = code p w := by
  rw [antisymm (mt (unordered hx).mp a) (mt (unordered hy).mp b), before_iff hx hy a b, before_iff hy hx b a]
  omega

theorem less (hx : Valid p v) (hy : Valid p w) :
    Before (atFields p v) (atFields p w) ↔ ¬nan p v ∧ ¬nan p w ∧ code p v < code p w := by
  by_cases a : nan p v
  · simp only [(unordered hx).mpr a, a, not_true_eq_false, false_and, iff_false]
    cases atFields p w <;> simp [Before]
  by_cases b : nan p w
  · simp only [(unordered hy).mpr b, b, not_true_eq_false, false_and, and_false, iff_false]
    cases atFields p v <;> simp [Before]
  simp only [before_iff hx hy a b, a, b, not_false_eq_true, true_and]

theorem same (hx : Valid p v) (hy : Valid p w) :
    Equal (atFields p v) (atFields p w) ↔ ¬nan p v ∧ ¬nan p w ∧ code p v = code p w := by
  by_cases a : nan p v
  · simp [Equal, (unordered hx).mpr a, a]
  by_cases b : nan p w
  · simp [Equal, (unordered hy).mpr b, b]
  simp only [equal_iff hx hy a b, a, b, not_false_eq_true, true_and]

theorem le (hx : Valid p v) (hy : Valid p w) :
    AtMost (atFields p v) (atFields p w) ↔ ¬nan p v ∧ ¬nan p w ∧ code p v ≤ code p w := by
  rw [AtMost, less hx hy, same hx hy, ← and_or_left, ← and_or_left,
    show code p v ≤ code p w ↔ code p v < code p w ∨ code p v = code p w by omega]

end ViveProofs.Arithmetic.Order
