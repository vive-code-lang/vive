-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Check
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Views.Worker.Control

/-! Bind a private-cell reload to the expression required by the
    source instruction. Its projection follows from the cached
    equation, and ordinary scalar validation checks that expression. -/
namespace Vive.Core.Native.ViewC.Motion
open C.Views (Vars)
open C.Views.Motion (Use Reload Primary)
open C.Scalar (Expr)
open C.Scalar.Motion (Need)
open ViewC.Group (ScalarRule)

def assignment (u : Use) (e : Expr) := C.Views.Block.assign u.dst e (C.Views.Control.name u.target)

structure Source (q : CheckedProc) (pc : Nat) (n : Need) (vars : Vars) (ins : Instr) (u : Use) where
  value : Expr
  ordinary : Primary vars value
  reload : Reload n u value
  effect : ScalarRule false Group.blank q pc vars ins (assignment u value)

private def proposed (vars : Vars) (ins : Instr) : Option Expr := do
  let .step op .. := ins | none
  let v ← ScalarC.Workers.writes op
  v.formula.targetAt (Group.homes vars)

def read (q : CheckedProc) (pc : Nat) (n : Need) (vars : Vars) (ins : Instr) (u : Use) :
    Option (Source q pc n vars ins u) := do
  let m ← n.previous u.key fun _ => true
  let e := n.projection (proposed vars ins) m
  if proof : Primary vars e ∧ Reload n u e then
    let effect ← Group.inspectScalar (ScalarC.Workers.bounds q) pc vars ins (assignment u e)
    return ⟨e,proof.1,proof.2,effect.down⟩
  none
end Vive.Core.Native.ViewC.Motion
