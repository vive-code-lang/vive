-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Projection.Mask
import Vive.Core.Native.ViewC.Group.Primitive
import Vive.Core.Native.ViewC.Group.Division
import Vive.Core.Native.ViewC.Group.Entry
import Vive.Core.Native.ViewC.Motion.Source
import Vive.Core.Native.ViewC.Iteration.Reload
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.Certification.Traversal

/-! A parsed worker with projected locals has a rule at every
    retained physical label. The corresponding source instruction
    has a successful word-demand check. The projection is private
    to this worker, so its caller observes full-width formals. -/
namespace Vive.Core.Native.ViewC.Projection
open Group (Member AccessPlan Fields)
open C.Views (Block)
variable {p : Checked} {texts : List String} {f : Member p texts} {root : String}

inductive Step (projected : Bool) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | primitive (h : Group.Primitive projected f plan pc loc ins b) : Step projected f plan pc loc ins b
  | division (spec : Group.Divides plan.stored pc projected f.worker q r x y yes no t) :
      Step projected f plan pc loc (.step (.divmod q r x y) yes no) (.calculation (.division t))
  | reload (cert : Motion.Source projected f.proc pc (f.motion.plan.need loc) f.worker.vars (.step op y n) u) :
      Step projected f plan pc loc (.step op y n) (.calculation (.saved u))
  | cached (alias : Iteration.Alias f pc loc b original) (ok : Group.Primitive projected f plan pc loc (.step op y n) original) :
      Step projected f plan pc loc (.step op y n) b
  | iteration (valid : Iteration.Step f pc loc ins b) : Step projected f plan pc loc ins b

abbrev Landing (cfg : Fields p root) (f : Member p texts) (plan : AccessPlan p root f.proc)
    (pc : Nat) (loc : String) (ins : Instr) :=
  Group.DispatchAt root f pc ins loc fun l => cfg.atLabel true f pc l (Step true f plan pc l) ins

def step? (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr)
    (projected : Bool) (loc : String) (b : Block) : Option (PLift (Step projected f plan pc loc ins b)) :=
  match ins,b with
  | .step (.divmod q r x y) a n,.calculation (.division t) =>
    if ok : Group.Divides plan.stored pc projected f.worker q r x y a n t then some ⟨.division ok⟩ else none
  | .step op y n,.calculation (.saved u) => do
    let spec ← Motion.read projected f.proc pc (f.motion.plan.need loc) f.worker.vars (.step op y n) u
    return ⟨.reload spec⟩
  | i,b => do
    if let some h := Group.checkPrimitive projected f plan pc loc i b then return ⟨.primitive h.down⟩
    if let some h := Iteration.check? f pc loc i b then return ⟨.iteration h.down⟩
    match i with
    | .step op y n => do
      let ⟨original,valid⟩ ← Iteration.alias? f pc loc b
      let step_ ← Group.checkPrimitive projected f plan pc loc (.step op y n) original
      return ⟨.cached valid step_.down⟩
    | _ => none

private def point (cfg : Fields p root) (f : Member p texts) (plan : AccessPlan p root f.proc) (row : Nat × String) :
    Result (PLift (∃ ins, f.proc.code[row.1]? = some ins ∧ Landing cfg f plan row.1 row.2 ins)) :=
  match f.proc.code[row.1]? with
  | some i => do
    let spec ← Group.dispatchAt cfg true f plan row.1 i row.2 (Step true f plan row.1) fun loc t =>
      (step? f plan row.1 i true loc t).elim (.error "unrecognized projected block") Except.ok
    return ⟨i,rfl,spec.down⟩
  | none => .error "missing projected block"

structure Body (cfg : Fields p root) (f : Member p texts) where
  plan : AccessPlan p root f.proc
  wide : C.Views.Wide f.worker.params
  width : WordDemand.ValidMask (mask f.worker.vars) plan.stored.get
  rows : ∀ row ∈ Group.locations f, ∃ ins, f.proc.code[row.1]? = some ins ∧ Landing cfg f plan row.1 row.2 ins

def inspect (cfg : Fields p root) (f : Member p texts) (plan : AccessPlan p root f.proc) : Option (Body cfg f) := do
  guard (f.worker.vars.any (·.word32))
  let storage := mask f.worker.vars
  if wide : C.Views.Wide f.worker.params then
    if widths : WordDemand.ValidMask storage plan.stored.get then
      let rows ← (Certification.all (point cfg f plan) (Group.locations f)).toOption
      return ⟨plan,wide,widths,rows.down⟩
  none

theorem Body.atLabel (h : Body cfg f) (site : f.proc.code[pc]? = some ins)
    (live : C.Views.Control.Attached f.worker loc pc) : Landing cfg f h.plan pc loc ins := by
  obtain ⟨_,known,at_⟩ := h.rows (pc,loc) (Group.attached site live)
  cases Option.some.inj (site.symm.trans known)
  exact at_

end Vive.Core.Native.ViewC.Projection
