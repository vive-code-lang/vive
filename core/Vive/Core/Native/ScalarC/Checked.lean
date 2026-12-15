-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.Core.IR.Program
import Vive.Core.Native.Integer

/-!
# Validation of a checked integer C block

Read the C operand expressions and the destination place outside the
block, then compare the parsed output with the allowed sequence of
scalar C actions. This correspondence specifies operators, types,
operands, temporary identity, write order and both continuations.
It consumes syntax from the actual output and produces no C text.
-/

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar
open Integer (CheckedPlan)

instance (fn : IntFn) : Decidable (fn = .cast) :=
  decidable_of_iff (fn matches .cast) (by cases fn <;> simp)

/-- A specialization can erase the last C jump to a refusal when the
    destination admits the whole source representation. -/
abbrev TotalCast (op : IntOp) :=
  op.fn = .cast ∧ op.dst.lo ≤ op.src.lower ∧ op.src.upper ≤ op.dst.hi

private abbrev temp := Object.temp 0

def constant (n : Int) : Expr :=
  if n < 0 then .binary .sub (.unary .negate (.literal .i64 (-n-1))) (.literal .int 1)
  else .literal .u64 n

def minusOne : Expr := .unary .negate (.literal .int 1)

def checks (g : Integer.Precheck) (a b : Expr) (no : String) : List Action :=
  match g with
  | .none => []
  | .count limit => [.branch (.binary .ge (.cast .u64 b) (.literal .int limit)) no]
  | .divisor min =>
    .branch (.binary .eq b (.literal .int 0)) no ::
      (min.map fun n => Action.branch
        (.andAlso (.binary .eq a (constant n)) (.binary .eq b minusOne)) no).toList

def count (mask : Nat) (b : Expr) : Expr :=
  .binary .band (.cast .u64 b) (.literal .int mask)

def operand (x : Integer.Operand) (a b : Expr) : Expr :=
  match x with
  | .left => a
  | .right => b
  | .zero => .literal .int 0
  | .scale m => .binary .shl (.literal .u64 1) (count m b)

def builtin : Integer.Builtin → Builtin
  | .add => .add | .sub => .sub | .mul => .mul

def compute (s : Integer.Stage) (a b : Expr) (no : String) : Action :=
  match s with
  | .convert => .overflow .add a (.literal .int 0) temp no
  | .overflow op x y => .overflow (builtin op) (operand x a b) (operand y a b) temp no
  | .shiftRight m => .assign temp (.binary .shr a (count m b))
  | .quotient => .assign temp (.binary .div a b)
  | .remainder false => .assign temp (.binary .rem a b)
  | .remainder true =>
    .assign temp (.cond (.binary .eq b minusOne) (.literal .int 0) (.binary .rem a b))

def boundTests (d : IntDomain) (value : Expr) : List Expr :=
  if d.hi < d.lo then [.literal .int 1] else
  let test := fun cmp n => Expr.binary cmp value (.cast (.fixed d.rep) (constant n))
  ((Integer.lowerTest? d).map (test .lt)).toList ++ ((Integer.upperTest? d).map (test .gt)).toList

def refinements (d : IntDomain) (no : String) (value : Expr := .load temp) (beforeCast := false) : List Action :=
  (Integer.boundChecks beforeCast Expr.orElse (boundTests d value)).map (Action.branch · no)

structure Operands where
  left : Expr
  right : Expr
  dst : Place
  deriving DecidableEq, Repr

def staged (plan : CheckedPlan) (args : Operands) (yes no : String) : Fragment :=
  let a := Expr.cast (.fixed plan.src) args.left
  let b := Expr.cast (.fixed plan.rightRep) args.right
  let checked := if plan.checksSource then
      refinements plan.sourceDomain no a true ++ [.assign temp (.cast (.fixed plan.dst.rep) a)]
    else checks plan.precheck a b no ++ [compute plan.compute a b no] ++ refinements plan.dst no
  ⟨[.fixed plan.dst.rep],checked ++ [.assign (.outer args.dst) (.load temp)],yes⟩

def block (plan : CheckedPlan) (args : Operands) (yes no : String) : Fragment :=
  if plan.checksDivisor ∧ args.right = .literal .u64 0 then ⟨[],[],no⟩
  else staged plan args yes no

/-- A physical home for each slot and the operand widening used when
    the compiler retains only its low word. -/
structure Homes where
  place : Nat → Option Place
  widen : Nat → Bool

def Homes.arg (h : Homes) : Arg → Option Expr
  | .lit w => some (.literal .u64 w.toNat)
  | .reg i => do
    let x := Expr.load (.outer (← h.place i))
    return if h.widen i then .cast .u64 x else x

def Homes.operands (h : Homes) (x y : Arg) (dst : Nat) : Option Operands := do
  return ⟨← h.arg x, ← h.arg y, ← h.place dst⟩

/-- Validate a parsed fragment with its original Core operands, checking
    the occurrence of each exterior object in the local scope. -/
structure Certificate (h : Homes) (op : IntOp) (x y : Arg) (dst : Nat) (yes no : String)
    (actual : Option Fragment) where
  plan : CheckedPlan
  args : Operands
  selected : Integer.checkedPlan? op = some plan
  inputs : h.operands x y dst = some args
  parsed : actual = some (block plan args yes no)

def certify? (h : Homes) (op : IntOp) (x y : Arg) (dst : Nat) (yes no : String)
    (actual : Option Fragment) : Option (Certificate h op x y dst yes no actual) :=
  match p : Integer.checkedPlan? op, a : h.operands x y dst with
  | some plan, some args =>
    if valid : actual = some (block plan args yes no)
    then some ⟨plan,args,p,a,valid⟩ else none
  | _, _ => none

end Vive.Core.Native.ScalarC
