-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Words

/-! Compare an unsigned quotient/remainder step to the complete parsed
    C block. Operand snapshots precede both writes. Either destination
    may be absent from the physical frame. -/

namespace Vive.Core.Native.ScalarC.Workers.Division
open Vive.C.Scalar

inductive Check where
  | alwaysRefuse | test | known
  deriving DecidableEq

def check : Arg → Check
  | .lit n => if n = 0 then .alwaysRefuse else .known
  | .reg _ => .test

def guardZero (how : Check) (divisor : Expr) (fail : String) : List Action :=
  if how = .test then [.branch (.unary .logicalNot (.binary .ne divisor (.literal .int 0))) fail] else []

def num := Expr.load (.temp 0)
def den := Expr.load (.temp 1)

def write (dst : Option Variable) (op : Binary) : List Action :=
  match dst with
  | none => []
  | some v => [.assign (.outer v.place) (.binary op num den)]

def workerBlock (how : Check) (lhs rhs : Expr) (q r : Option Variable) (ok fail : String) : Fragment :=
  if how = .alwaysRefuse then ⟨[],[],fail⟩
  else if q.isNone && r.isNone then ⟨[],guardZero how rhs fail,ok⟩
  else ⟨[.u64,.u64], [.initializeConst 0 lhs,.initializeConst 1 rhs] ++
    guardZero how den fail ++ write q .div ++ write r .rem,ok⟩

abbrev IsWord (v : Option Variable) := v.all (·.ty == .u64) = true

abbrev Valid (w : Worker) (pcs : List Nat) (q r : Nat) (x y : Arg) (yes no : Nat) :=
  WordArg w x ∧ WordArg w y ∧ IsWord (binding w q) ∧ IsWord (binding w r) ∧
    (check y ≠ .alwaysRefuse → yes ∈ pcs) ∧ (check y ≠ .known → no ∈ pcs)

def expectedWith (h : Homes) (w : Worker) (q r : Nat) (x y : Arg) (yes no : Nat) : Option Block := do
  return .transfer (workerBlock (check y) (← h.arg x) (← h.arg y)
    (binding w q) (binding w r) (C.label yes) (C.label no))

def expected (w : Worker) := expectedWith (layout w) w

abbrev Certifies (w : Worker) (pcs : List Nat) (q r : Nat) (x y : Arg) (yes no : Nat) (b : Block) :=
  Valid w pcs q r x y yes no ∧ expected w q r x y yes no = some b

end Vive.Core.Native.ScalarC.Workers.Division
