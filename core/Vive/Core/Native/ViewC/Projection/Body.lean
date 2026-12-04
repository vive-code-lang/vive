-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Projection.Mask
import Vive.Core.Native.ViewC.Group.Primitive
import Vive.Core.Native.ViewC.Group.Fields
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.Core.Native.ScalarC.Workers

/-! A parsed worker with projected locals has a rule at every
    retained physical label. The corresponding source instruction
    has a successful word-demand check. The projection is private
    to this worker, so its caller observes full-width formals. -/
namespace Vive.Core.Native.ViewC.Projection
open C.Views (Vars)
open WordDemand (Mask narrow)

open Group (Member AccessPlan Fields)
open C.Views (Vars Block)
variable {p : Checked} {texts : List String} {f : Member p texts} {root : String}

def At (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) :=
  ∃ b, Group.plain b ∧ f.worker.fetch loc = some b ∧ Group.Primitive true f plan pc loc i (C.Views.Control.target b)

private def point (f : Member p texts) (plan : AccessPlan p root f.proc) (row : Nat × String) :
    Result (PLift (∃ ins, f.proc.code[row.1]? = some ins ∧ At f plan row.1 row.2 ins)) :=
  match f.proc.code[row.1]?, fetch : f.worker.fetch row.2 with
  | some i,some b => do
    if simple : Group.plain b then
      if let some spec := Group.checkPrimitive true f plan row.1 row.2 i (C.Views.Control.target b) then
        return ⟨i,rfl,b,simple,fetch,spec.down⟩
    throw "unrecognized projected block"
  | _,_ => .error "missing projected block"

structure Body (cfg : Fields p root) (f : Member p texts) where
  plan : AccessPlan p root f.proc
  wide : C.Views.Wide f.worker.params
  widths : (List.range f.proc.code.size).all (fun pc => WordDemand.valid (mask f.worker.vars) plan.stored.get pc f.proc.code[pc]!)
  fields : ∀ pc ∈ List.range f.proc.code.size, BitDemand.Flow.original cfg.read f.proc.decl.name pc f.proc.code[pc]!
  rows : ∀ row ∈ Group.locations f, ∃ ins, f.proc.code[row.1]? = some ins ∧ At f plan row.1 row.2 ins

def inspect (cfg : Fields p root) (f : Member p texts) (plan : AccessPlan p root f.proc) : Option (Body cfg f) := do
  guard (f.worker.vars.any (·.word32))
  let storage := mask f.worker.vars
  if wide : C.Views.Wide f.worker.params then
    if widths : (List.range f.proc.code.size).all (fun pc => WordDemand.valid storage plan.stored.get pc f.proc.code[pc]!) then
      if fields : ∀ pc ∈ List.range f.proc.code.size, BitDemand.Flow.original cfg.read f.proc.decl.name pc f.proc.code[pc]! then
        let rows ← (ScalarC.Workers.each (point f plan) (Group.locations f)).toOption
        return ⟨plan,wide,widths,fields,rows.down⟩
  none

variable {pc : Nat} {ins : Instr} {cfg : Fields p root} (h : Body cfg f) (site : f.proc.code[pc]? = some ins)
include site h

theorem Body.width : WordDemand.valid (mask f.worker.vars) h.plan.stored.get pc ins := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
  simpa [getElem!_pos f.proc.code pc bound,eq] using List.all_eq_true.mp h.widths pc (List.mem_range.mpr bound)

theorem Body.intact : BitDemand.Flow.original cfg.read f.proc.decl.name pc ins := by
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
  simpa only [getElem!_pos f.proc.code pc bound,eq] using h.fields pc (List.mem_range.mpr bound)

theorem Body.atLabel (live : C.Views.Control.Attached f.worker loc pc) : At f h.plan pc loc ins := by
  obtain ⟨_,known,at_⟩ := h.rows (pc,loc) (Group.attached site live)
  cases Option.some.inj (site.symm.trans known)
  exact at_

end Vive.Core.Native.ViewC.Projection
