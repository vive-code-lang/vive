-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Order.Key
import Vive.Compiler.Correspondence.Conversion.Order

/-!
# Numerical selection for IEEE comparisons and extrema

Equality and order compare exact numerical values, so the input
zeros compare equal and any unordered value makes the predicate
false. An extremum with one NaN selects the other operand. Two
NaNs select the canonical quiet NaN. For opposite signed zeros,
negative zero precedes positive zero when selecting the extremum.
The key algorithm implements these specifications at either width.
-/

namespace ViveProofs.Arithmetic.Order

open Vive.IEEE (Precision Raw Number)
open Floating (Fields Valid magnitude significand)

variable {p : Precision} {v w : Fields}
open Floating (encoding)

abbrev Operation := Vive.Compiler.Correspondence.Conversion.Order.Operation

def pick (p : Precision) (upper : Bool) (v w : Fields) :=
  if atFields p v = .unordered then
    if atFields p w = .unordered then (Vive.IEEE.quietNaN p).toNat else encoding p w
  else if atFields p w = .unordered then encoding p v
  else if (if upper then Earlier p w v else Earlier p v w) then encoding p v else encoding p w

def value (p : Precision) (v w : Fields) : Operation → Nat
  | .eq => if Equal (atFields p v) (atFields p w) then 1 else 0
  | .lt => if Before (atFields p v) (atFields p w) then 1 else 0
  | .le => if AtMost (atFields p v) (atFields p w) then 1 else 0
  | .min => pick p false v w
  | .max => pick p true v w

def operand (p : Precision) (x : UInt64) := Floating.unpack p (Floating.input p x)
def output (p : Precision) (op : Operation) (x y : UInt64) := value p (operand p x) (operand p y) op

def sentinel (p : Precision) (upper : Bool) := if upper then 0 else ceiling p

def fromKeys (p : Precision) (upper : Bool) (v w : Fields) :=
  let u := sentinel p upper
  let a := key p true v u
  let b := key p true w u
  if (if upper then b < a else a < b) then encoding p v
  else if b = u then (Vive.IEEE.quietNaN p).toNat else encoding p w

theorem pick_keys (h : Valid p v) (t : Valid p w) (upper : Bool) : fromKeys p upper v w = pick p upper v w := by
  simp only [fromKeys, pick, key, unordered h, unordered t]
  by_cases a : nan p v
  · by_cases b : nan p w
    · simp [a, b]
    · have bound := index_bound t b true
      cases upper <;> simp [sentinel, a, b, Nat.ne_of_gt bound.1, Nat.ne_of_lt bound.2, Nat.not_lt.mpr (Nat.le_of_lt bound.2)]
  by_cases b : nan p w
  · have bound := index_bound h a true
    cases upper <;> simp [sentinel, a, b, bound.1, bound.2]
  · have bound := index_bound t b true
    have lt := extrema_lt h t a b
    have gt := extrema_lt t h b a
    cases upper <;> simp [sentinel, a, b, Nat.ne_of_gt bound.1, Nat.ne_of_lt bound.2, lt, gt]

end ViveProofs.Arithmetic.Order
