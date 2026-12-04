-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Division
import Vive.Core.Native.ObjectC.Machine.Integers

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open ScalarC.Workers.Division (workerBlock check)
open C.Scalar (Variable Expr Fragment)

/-- The two results have declared, writable word destinations.
    A matching C block takes both operand snapshots before writing. -/
abbrev Assignable (ctx : Scope) (i : Nat) (v : Variable) :=
  ctx.address i = some v.place ∧ v.ty = .u64 ∧ Machine.mutable ctx i

def divisionHome (ctx : Scope) (i : Nat) : Option {v // Assignable ctx i v} := do
  let dst ← ctx.vars[i]?
  let v := Variable.mk .u64 dst.name dst.pointer
  if h : Assignable ctx i v then return ⟨v,h⟩
  none

def Divides (ctx : Scope) (q r : Nat) (a b : Arg) (y n : Nat) (frag : Fragment) :=
  ∃ (x z : Expr) (d e : Variable), ctx.words.arg a = some x ∧ ctx.words.arg b = some z ∧
    Assignable ctx q d ∧ Assignable ctx r e ∧
    frag = workerBlock (check b) x z (some d) (some e) (C.label y) (C.label n)

private def lookup (m : Option α) : Option {x // m = some x} :=
  match m with
  | some x => some ⟨x,rfl⟩
  | none => none

def division (ctx : Scope) (q r : Nat) (a b : Arg) (y n : Nat) (frag : Fragment) :
    Option (PLift (Divides ctx q r a b y n frag)) := do
  let ⟨x,left⟩ ← lookup (ctx.words.arg a)
  let ⟨z,right⟩ ← lookup (ctx.words.arg b)
  let ⟨d,quot⟩ ← divisionHome ctx q
  let ⟨e,rem⟩ ← divisionHome ctx r
  if h : frag = workerBlock (check b) x z (some d) (some e) (C.label y) (C.label n) then
    return ⟨⟨x,z,d,e,left,right,quot,rem,h⟩⟩
  none

end Vive.Core.Native.ObjectC.Group
