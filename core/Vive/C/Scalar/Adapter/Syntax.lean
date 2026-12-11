-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Syntax

/-! Public scalar and tuple signatures. A wrapper describes the checks
    on its inputs and names the worker that writes its staged results. -/
namespace Vive.C.Scalar

structure Adapter where
  name : String
  /-- The pointer flag describes passing a by-value input to the worker by address. -/
  inputs : List Variable
  result : CType
  checks : List Expr
  target : String
  deriving Repr, DecidableEq

def Variable.mode (v : Variable) := (v.ty, v.pointer)

abbrev Adapter.Calls (a : Adapter) (w : Worker B) :=
  a.target = w.name ∧ w.params.map Variable.mode = a.inputs.map Variable.mode ++ [(a.result, true)]

inductive RangeTest where
  | valid (i : Nat)
  | apart (i j : Nat)
  deriving DecidableEq, Repr

/-- The public wrapper's branch after a worker returns. A worker
with an explicit fault code succeeds exactly on status one. -/
inductive StatusTest where
  | nonzero | one
  deriving DecidableEq, Repr

def StatusTest.accepts (t : StatusTest) (status : Int) :=
  match t with
  | .nonzero => status != 0
  | .one => status == 1

theorem StatusTest.boolean (test : StatusTest) (ok : Bool) : test.accepts (if ok then 1 else 0) = ok := by
  cases test <;> cases ok <;> rfl

structure TupleAdapter where
  name : String
  inputs : List Variable
  outputs : List String
  resultType : Option String
  checks : List Expr
  ranges : List RangeTest
  target : String
  deriving DecidableEq, Repr

end Vive.C.Scalar
