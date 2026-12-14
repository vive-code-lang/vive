-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Column
import Vive.C.Views.Tiling.Limits

/-! Read a guarded, increasing column loop. Body transfers advance to
    the immediate next statement, including explicit jumps to a
    following empty label. The row's entries are numbered in order
    for comparison with the selected source graph. -/
namespace Vive.C.Views.Tiling
open Scalar (Expr Place Tokens)
open Counted (Loop Statement operand constant)

structure Strip where
  loop : Loop
  limits : List Limit
  guard_ : Expr
  labels : List String
  deriving DecidableEq, Repr

private def success : Statement → Option String
  | .assign _ _ label => some label
  | .byte none t => if t.failure.isNone then some t.success else none
  | .packed t => if t.refusal.isNone then some t.success else none
  | _ => none

private def point (ts : Tokens) : Option (Statement × Option String × Tokens) := do
  if let some (op,.name label :: .symbol ":" :: .symbol ";" :: rest) := Statement.parse ts then
    guard (success op == some label)
    return (op,some label,rest)
  let ((dst,expr),rest) ← Affine.Column.assignment ts
  return (.assign dst expr "",none,rest)

private def body : Fuel → Read (List Statement × List String)
  | _,.symbol "}" :: rest => some (([],[]),rest)
  | .more next,ts => do
    let (op,mark,rest) ← point ts
    let ((tail,labels),ts) ← body (next ()) rest
    return ((op::tail,mark.toList ++ labels),ts)
  | _,_ => none

private def rows (other : String) (base : Nat) (ops : List Statement) : String × String × Counted.Rows :=
  let label := fun i : Nat => "@" ++ other ++ "_tile_" ++ toString (base+i)
  let next := label (ops.length+2)
  let head := (label 0,Statement.jump (label 1))
  let middle := ops.zipIdx.map fun (op,j) => (label (j+1),op.labels (fun _ => label (j+2)))
  (label 0,next,head :: middle ++ [(label (ops.length+1),Statement.jump next)])

def Strip.parse : Read Strip := do
  let (.load (.outer until_),cond_,idx) ← Affine.Column.start | failure
  let limits := limits? cond_
  guard (cond_ == expected idx limits)
  let (ops,labels) ← body (.length (← get))
  let (exit,other) ← Affine.Column.finish idx
  let some base := (other.drop 1).toNat? | failure
  let (first,next,body_) := rows other base ops
  let m := Expr.cond (.binary .gt (operand until_) (operand idx)) (.binary .sub (operand until_) (operand idx)) (.literal .int 0)
  let gate : Ordered := ⟨m,1,UInt64.size.pred.toUInt64,first,other⟩
  let loop := Loop.mk gate idx until_ none body_ next exit
  return ⟨loop,limits,cond_,labels⟩

end Vive.C.Views.Tiling
