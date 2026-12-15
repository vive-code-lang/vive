-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Check
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Views.Worker.Control

/-! Bind a private-cell reload to the expression required by the
    source instruction. The cached equation and the scalar rule
    check that expression. Projected workers reload full-width words. -/
namespace Vive.Core.Native.ViewC.Motion
open C.Views (Vars)
open C.Views.Motion (Use Reload Spelling)
open C.Scalar (Expr)
open C.Scalar.Motion (Need)
open ViewC.Group (ScalarRule)

def assignment (u : Use) (e : Expr) := C.Views.Block.assign u.dst e (C.Views.Control.name u.target)

structure Source (projected : Bool) (q : CheckedProc) (pc : Nat) (n : Need) (vars : Vars) (ins : Instr) (u : Use) where
  value : Expr
  memo : Expr
  ordinary : Spelling vars memo value
  reload : Reload n u memo
  wide : projected → (C.Views.word? vars u.dst).isSome
  effect : ScalarRule projected Group.blank q pc vars ins (assignment u value)

private def proposed (vars : Vars) (ins : Instr) : Option Expr := do
  let .step op .. := ins | none
  let v ← ScalarC.Workers.writes op
  v.formula.targetAt (Group.raw vars)

def read (projected : Bool) (q : CheckedProc) (pc : Nat) (n : Need) (vars : Vars) (ins : Instr) (u : Use) :
    Option (Source projected q pc n vars ins u) := do
  let m ← n.previous u.key fun _ => true
  let e := n.projection (proposed vars ins) m
  if proof : Reload n u e ∧ (projected → (C.Views.word? vars u.dst).isSome) then
    let actual ← C.Views.Motion.extend vars e
    let effect ← Group.inspectScalarRule projected Group.blank (ScalarC.Workers.bounds q) pc vars ins (assignment u actual.val)
    return ⟨actual.val,e,actual.property,proof.1,proof.2,effect.down⟩
  none
end Vive.Core.Native.ViewC.Motion
