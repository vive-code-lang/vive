-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Access
import Vive.Core.Native.ViewC.Group.Locations
import Vive.Core.Native.ViewC.Group.Scalars

/-! The per-label primitive rules. With a demand proof, a local
    word assignment may retain only its declared physical bits. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Block)
variable {p : Checked} {texts : List String} {root : String}

inductive Primitive (projected : Bool) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | plain (h : ViewC.block f.worker.vars i b) : Primitive projected f plan pc loc i b
  | scalar (h : Group.ScalarRule projected plan.words.rows f.proc pc f.worker.vars i b) : Primitive projected f plan pc loc i b
  | access (h : Group.permitted plan pc f.worker.vars op y n cond_ t (f.under loc)) :
      Primitive projected f plan pc loc (.step op y n) (.byte cond_ t)
  | field (h : Group.permittedField plan pc f.worker.vars op y n t (f.under loc)) :
      Primitive projected f plan pc loc (.step op y n) (.packed t)

def checkPrimitive (projected : Bool) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) (b : Block) :
    Option (PLift (Primitive projected f plan pc loc i b)) :=
  match i,b with
  | .step op y n,.byte guard_ t =>
    if h : Group.permitted plan pc f.worker.vars op y n guard_ t (f.under loc) then some ⟨.access h⟩ else none
  | .step op y n,.packed t =>
    if h : Group.permittedField plan pc f.worker.vars op y n t (f.under loc) then some ⟨.field h⟩ else none
  | i,b => do
    if h : ViewC.block f.worker.vars i b then return ⟨.plain h⟩
    let h ← Group.inspectScalarRule projected plan.words.rows plan.stored pc f.worker.vars i b
    return ⟨.scalar h.down⟩

end Vive.Core.Native.ViewC.Group
