-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Check
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Views.Worker.Control

/-! Bind a private-cell reload to the expression required by the
    source instruction. Its projection follows from the cached
    equation, and ordinary scalar validation checks that expression. -/
namespace Vive.Core.Native.ViewC.Motion
open C.Views (Vars)
open C.Views.Motion (Use Reload Spelling)
open C.Scalar (Expr)
open C.Scalar.Motion (Need)
open ViewC.Group (ScalarRule)

def assignment (u : Use) (e : Expr) := C.Views.Block.assign u.dst e (C.Views.Control.name u.target)

structure Source (q : CheckedProc) (pc : Nat) (n : Need) (vars : Vars) (ins : Instr) (u : Use) where
  value : Expr
  memo : Expr
  ordinary : Spelling vars memo value
  reload : Reload n u memo
  effect : ScalarRule false Group.blank q pc vars ins (assignment u value)

private def proposed (vars : Vars) (ins : Instr) : Option Expr := do
  let .step op .. := ins | none
  let v ← ScalarC.Workers.writes op
  v.formula.targetAt (Group.raw vars)

def read (q : CheckedProc) (pc : Nat) (n : Need) (vars : Vars) (ins : Instr) (u : Use) :
    Option (Source q pc n vars ins u) := do
  let m ← n.previous u.key fun _ => true
  let e := n.projection (proposed vars ins) m
  if proof : Reload n u e then
    let actual ← C.Views.Motion.extend vars e
    let effect ← Group.inspectScalar (ScalarC.Workers.bounds q) pc vars ins (assignment u actual.val)
    return ⟨actual.val,e,actual.property,proof,effect.down⟩
  none
end Vive.Core.Native.ViewC.Motion
