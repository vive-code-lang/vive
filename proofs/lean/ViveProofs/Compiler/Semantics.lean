-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Integer
import ViveProofs.Arithmetic.Evaluation

/-!
# Semantics of the native checked-integer plan

The native emitter constructs a `CheckedPlan` before rendering its C statement.
Here a plan runs on the values of its two typed operands. Overflow builtins
operate on mathematical integers and test the destination representation.
Signed right shift propagates the sign bit. The model requires the quotient
to fit the source representation before evaluating C division or remainder,
even when integer promotion would allow a wider intermediate.

`undefined` marks a target operation outside the modeled semantics.
`refused` takes the ordinary refusal edge. Only `value` commits a write.
C text rendering, the compiler and its target ABI are trusted.
-/

namespace ViveProofs.Compiler
open Vive.Core Vive.Core.Native.Integer Arithmetic

inductive Outcome where
  | undefined
  | refused
  | value (n : Int)
  deriving DecidableEq, Repr

def outcome : Option Int → Outcome
  | none => .refused
  | some n => .value n

def rejects (check : Precheck) (a b : Int) : Bool :=
  match check with
  | .none => false
  | .count limit => (intWord b).toNat ≥ limit
  | .divisor min => b == 0 || (min == some a && b == -1)

def operand (x : Operand) (a b : Int) : Option Int :=
  match x with
  | .left => some a
  | .right => some b
  | .zero => some 0
  | .scale mask =>
    let k := intWord b &&& mask.toUInt64
    if k.toNat < 64 then some ((1 : UInt64) <<< k).toNat else none

def builtin (f : Builtin) (a b : Int) : Int :=
  match f with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

def overflow (r : IntRep) (n : Int) : Outcome :=
  if r.lower ≤ n ∧ n ≤ r.upper then .value n else .refused

def compute (stage : Stage) (src dst : IntRep) (a b : Int) : Outcome :=
  match stage with
  | .convert => overflow dst a
  | .overflow f lhs rhs =>
    match operand lhs a b, operand rhs a b with
    | some x, some y => overflow dst (builtin f x y)
    | _, _ => .undefined
  | .shiftRight mask =>
    let k := (intWord b).toNat &&& mask
    if k < src.bits then .value (represent dst (a >>> k)) else .undefined
  | .quotient =>
    if b ≠ 0 ∧ src.lower ≤ a.tdiv b ∧ a.tdiv b ≤ src.upper then
      .value (represent dst (a.tdiv b))
    else .undefined
  | .remainder zeroOnNegOne =>
    if zeroOnNegOne && b == -1 then .value 0
    else if b ≠ 0 ∧ src.lower ≤ a.tdiv b ∧ a.tdiv b ≤ src.upper then
      .value (represent dst (a.tmod b))
    else .undefined

def finish (d : IntDomain) : Outcome → Outcome
  | .value n =>
    if (lowerTest? d).any (n < ·) || (upperTest? d).any (· < n)
    then .refused else .value n
  | other => other

def run (p : CheckedPlan) (a b : Int) : Outcome :=
  if rejects p.precheck a b then .refused
  else finish p.dst (compute p.compute p.src p.dst.rep a b)

theorem outside (hd : Representable d) (bad : ¬ InRange d.rep n) : checked d n = none := by
  unfold checked Representable InRange at *
  split <;> first | rfl | omega

theorem finish_value (fit : InRange d.rep n) : finish d (.value n) = outcome (checked d n) := by
  have lower : (lowerTest? d).any (n < ·) = decide (n < d.lo) := by
    by_cases h : d.lo = d.rep.lower
    · simp [lowerTest?, h, Int.not_lt.mpr fit.1]
    · simp [lowerTest?, h]
  have upper : (upperTest? d).any (· < n) = decide (d.hi < n) := by
    by_cases h : d.hi = d.rep.upper
    · simp [upperTest?, h, Int.not_lt.mpr fit.2]
    · simp [upperTest?, h]
  simp only [finish, lower, upper, Bool.or_eq_true, decide_eq_true_eq, checked]
  split <;> split <;> first | rfl | omega

theorem finish_overflow (hd : Representable d) (n : Int) :
    finish d (overflow d.rep n) = outcome (checked d n) := by
  unfold overflow
  split
  · exact finish_value ‹_›
  · rename_i bad
    rw [outside hd bad]
    rfl

end ViveProofs.Compiler
