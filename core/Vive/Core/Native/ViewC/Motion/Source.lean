-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Motion.Check
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.C.Views.Worker.Control

/-! Bind a private-cell reload to the expression required by the
    source instruction. The cached equation and the scalar rule
    check that expression. A copy used by another motion equation must stay exact. -/
namespace Vive.Core.Native.ViewC.Motion
open C.Views (Vars)
open C.Views.Motion (Use Reload Spelling Plan)
open C.Scalar (Expr)
open C.Scalar.Motion (Memo)
open ViewC.Group (ScalarRule)

def assignment (u : Use) (e : Expr) := C.Views.Block.assign u.dst e (C.Views.Control.name u.target)

/-- An exact copy is needed only when a later batch reads the
    destination or relies on its equality to the private cell. -/
abbrev Tracked (plan : Plan) (u : Use) :=
  let next := plan.need u.target
  u.dst ∈ next.inputs ∨ Memo.copy u.key u.dst ∈ next.saved

structure Source (projected : Bool) (q : CheckedProc) (pc : Nat) (plan : Plan) (loc : String) (vars : Vars) (ins : Instr) (u : Use) where
  value : Expr
  memo : Expr
  ordinary : Spelling vars memo value
  reload : Reload (plan.need loc) u memo
  exactCopy : projected → (C.Views.word? vars u.dst).isSome ∨ ¬ Tracked plan u
  effect : ScalarRule projected Group.blank q pc vars ins (assignment u value)

private def proposed (vars : Vars) (ins : Instr) : Option Expr := do
  let .step op .. := ins | none
  let v ← ScalarC.Workers.writes op
  v.formula.targetAt (Group.raw vars)

def read (projected : Bool) (q : CheckedProc) (pc : Nat) (plan : Plan) (loc : String) (vars : Vars) (ins : Instr) (u : Use) :
    Option (Source projected q pc plan loc vars ins u) := do
  let n := plan.need loc
  let m ← n.previous u.key fun _ => true
  let e := n.projection (proposed vars ins) m
  if proof : Reload n u e ∧ (projected → (C.Views.word? vars u.dst).isSome ∨ ¬ Tracked plan u) then
    let actual ← C.Views.Motion.extend vars e
    let effect ← Group.inspectScalarRule projected Group.blank (ScalarC.Workers.bounds q) pc vars ins (assignment u actual.val)
    return ⟨actual.val,e,actual.property,proof.1,proof.2,effect.down⟩
  none
end Vive.Core.Native.ViewC.Motion
