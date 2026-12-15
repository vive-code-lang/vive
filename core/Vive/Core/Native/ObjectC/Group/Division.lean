-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Division
import Vive.Core.Native.ObjectC.Machine.Integers

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open ScalarC.Workers.Division (workerBlock check small Precision)
open C.Scalar (Variable Expr Fragment)

/-- A visible result needs a writable word. A result beyond the C
    frame has no physical home and cannot appear as an operand. -/
abbrev Assignable (ctx : Scope) (i : Nat) : Option Variable → Prop
  | none => ctx.vars.length ≤ i
  | some v => ctx.address i = some v.place ∧ v.ty = .u64 ∧ Machine.mutable ctx i

def divisionHome (ctx : Scope) (i : Nat) : Option {v // Assignable ctx i v} :=
  match h : ctx.vars[i]? with
  | none => some ⟨none,List.getElem?_eq_none_iff.mp h⟩
  | some dst =>
    let v := Variable.mk .u64 dst.name dst.pointer
    if home : Assignable ctx i (some v) then some ⟨some v,home⟩ else none

def Divides (plan : ScalarC.Workers.Bounds proc) (pc : Nat) (ctx : Scope) (q r : Nat) (a b : Arg) (y n : Nat) (frag : Fragment) :=
  ∃ (x z : Expr) (d e : Option Variable), ctx.words.arg a = some x ∧ ctx.words.arg b = some z ∧
    Assignable ctx q d ∧ Assignable ctx r e ∧
    Precision (plan.get.upper? pc) (small frag) a b ∧
    frag = workerBlock (check b) x z d e (C.label y) (C.label n) (small frag)

private def lookup (m : Option α) : Option {x // m = some x} :=
  match m with
  | some x => some ⟨x,rfl⟩
  | none => none

def division (plan : ScalarC.Workers.Bounds proc) (pc : Nat) (ctx : Scope) (q r : Nat) (a b : Arg) (y n : Nat) (frag : Fragment) :
    Option (PLift (Divides plan pc ctx q r a b y n frag)) := do
  let ⟨x,left⟩ ← lookup (ctx.words.arg a)
  let ⟨z,right⟩ ← lookup (ctx.words.arg b)
  let ⟨d,quot⟩ ← divisionHome ctx q
  let ⟨e,rem⟩ ← divisionHome ctx r
  if h : Precision (plan.get.upper? pc) (small frag) a b ∧
      frag = workerBlock (check b) x z d e (C.label y) (C.label n) (small frag) then
    return ⟨⟨x,z,d,e,left,right,quot,rem,h⟩⟩
  none

end Vive.Core.Native.ObjectC.Group
