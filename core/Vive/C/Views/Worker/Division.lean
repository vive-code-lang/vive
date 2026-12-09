-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Variables
import Vive.C.Scalar.Divmod

/-! An unsigned C division snapshots two words, optionally branches
    on a zero divisor and then stores the requested results. Each
    expression uses the snapshot even when a destination is also
    an operand. -/
namespace Vive.C.Views
open Scalar (Expr Place Binary Action Fragment Number)

structure Division where
  left : Expr
  right : Expr
  zero : Option String
  quotient : Option Place
  remainder : Option Place
  finish : String
  narrow : Bool
  deriving DecidableEq, Repr

namespace Division
open Scalar.Divmod (num den)
private def test_ := Expr.unary .logicalNot (.binary .ne den (.literal .int 0))

private def preflight : List Action → Option String × List Action
  | .branch e label::tail => if e == test_ then (some label,tail) else (none,.branch e label::tail)
  | xs => (none,xs)

private def destination (op : Binary) : List Action → Option Place × List Action
  | .assign (.outer dst) e :: rest =>
    if e == Expr.binary op num den then (some dst,rest) else (none,.assign (.outer dst) e :: rest)
  | xs => (none,xs)

def read (f : Fragment) : Option Division := do
  let narrow := Scalar.Divmod.small f
  guard (f.declarations == Scalar.Divmod.declarations narrow)
  let .initializeConst 0 x :: .initializeConst 1 y :: ops := f.body | none
  let (no,ops) := preflight ops
  let (q,ops) := destination .div ops
  let (r,ops) := destination .rem ops
  guard ops.isEmpty
  return ⟨x,y,no,q,r,f.next,narrow⟩

def store (vars : Vars) (s : Slots) (op : Binary) (x y : Number) : Option Place → Option Slots
  | none => some s
  | some p => do putWord vars s p (toWord (← Scalar.binary op x y))

def step (t : Division) (vars : Vars) (s : Slots) : Option (String × Slots) := do
  let get := lookup vars s
  let x ← (Expr.cast (Scalar.CType.wordWidth t.narrow) t.left).eval get
  let y ← (Expr.cast (Scalar.CType.wordWidth t.narrow) t.right).eval get
  if let some fail := t.zero then
    if y.val == 0 then return (fail,s)
  let next ← store vars s .div x y t.quotient
  return (t.finish,← store vars next .rem x y t.remainder)

end Division
end Vive.C.Views
