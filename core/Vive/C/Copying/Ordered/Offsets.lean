-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Model
import Vive.C.Views.Runtime.Model

/-! Bind the size_t locals at a copy step in the flat 64-bit C
    model and evaluate the expressions from the actual header. -/
namespace Vive.C.Copying.Ordered

open Scalar (Expr)
open Views.Runtime (Bindings number lookup)

structure Offsets where
  first : Expr
  size : Expr
  target : Expr
  source : Expr
  current : Expr
  deriving Repr, DecidableEq

structure Context where
  n : Nat
  reverse : Bool
  distance : Nat := 0
  width : Nat := 0
  done : Nat := 0
  count : Nat := 0

def Context.inputs (c : Context) : Bindings :=
  [(.name "n",number c.n.toUInt64),(.name "reverse",Scalar.truth c.reverse),
   (.name "distance",number c.distance.toUInt64),(.name "width",number c.width.toUInt64),
   (.name "done",number c.done.toUInt64),(.name "count",number c.count.toUInt64),(.name "i",number c.done.toUInt64)]

def Context.get (c : Context) (e : Expr) := (e.eval (lookup c.inputs)).map fun v => v.val.toNat

namespace Formula
def var (name : String) : Expr := .load (.outer (.name name))
def sub := Expr.binary .sub
def choose := Expr.cond (var "reverse")
def zero := Expr.literal .int 0
def rest := sub (var "n") (var "done")
end Formula

open Formula

def positions : Offsets where
  first := choose (sub (var "n") (var "distance")) zero
  size := .cond (.binary .lt (var "done") rest) (var "done") rest
  target := choose (sub rest (var "count")) (var "done")
  source := choose (sub (var "n") (var "count")) zero
  current := choose (sub (sub (var "n") (var "i")) (var "width")) (var "i")

end Vive.C.Copying.Ordered
