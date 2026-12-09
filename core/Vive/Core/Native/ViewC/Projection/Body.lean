-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Projection.Mask
import Vive.Core.Native.ViewC.Group.Primitive
import Vive.Core.Native.ViewC.Group.Division
import Vive.Core.Native.ViewC.Group.Order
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

inductive Step (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | primitive (h : Group.Primitive true f plan pc loc ins b) : Step f plan pc loc ins b
  | division (spec : Group.Divides plan.stored pc true f.worker q r x y yes no t) :
      Step f plan pc loc (.step (.divmod q r x y) yes no) (.calculation (.division t))

private def step? (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (ins : Instr) (b : Block) :
    Option (PLift (Step f plan pc loc ins b)) :=
  match ins,b with
  | .step (.divmod q r x y) a n,.calculation (.division t) =>
    if ok : Group.Divides plan.stored pc true f.worker q r x y a n t then some ⟨.division ok⟩ else none
  | i,b => do return ⟨.primitive (← Group.checkPrimitive true f plan pc loc i b).down⟩

def At (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) :=
  ∃ b, Group.plain b ∧ f.worker.fetch loc = some b ∧ Step f plan pc loc i (C.Views.Control.target b)

def conditional (b : Block) := b matches .preheader _ | .capacity _

inductive Landing (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) : Prop where
  | direct (h : At f plan pc loc i)
  | choice (fetch : f.worker.fetch loc = some b) (kind : conditional b) (ok : Group.Choice root f pc i b d)
      (y : C.Views.Control.Attached f.worker d.yes pc) (n : C.Views.Control.Attached f.worker d.no pc)
      (yes : At f plan pc d.yes i) (no : At f plan pc d.no i)
  | prefixScan (fetch : f.worker.fetch loc = some (.prefixScan t)) (ready : Native.ViewC.Prefix.Ready f pc t)
      (here : C.Views.Control.Attached f.worker t.fallback pc) (at_ : At f plan pc t.fallback i)

private def ordinary? (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) :
    Option (PLift (At f plan pc loc i)) :=
  match fetch : f.worker.fetch loc with
  | some b => do
    if simple : Group.plain b then
      return ⟨b,simple,fetch,(← step? f plan pc loc i (C.Views.Control.target b)).down⟩
    none
  | none => none

private def landed? (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) :
    Option (PLift (Landing f plan pc loc i)) :=
  match fetch : f.worker.fetch loc with
  | some b => do
    if simple : Group.plain b then
      return ⟨.direct ⟨b,simple,fetch,(← step? f plan pc loc i (C.Views.Control.target b)).down⟩⟩
    if let .prefixScan t := b then
      if h : f.worker.fetch loc = some (.prefixScan t) ∧ C.Views.Control.Attached f.worker t.fallback pc then
        return ⟨.prefixScan h.1 (← Native.ViewC.Prefix.check f pc t) h.2 (← ordinary? f plan pc t.fallback i).down⟩
    if kind : conditional b then
      let ⟨d,ok⟩ ← Group.choice? root f pc i b
      if h : C.Views.Control.Attached f.worker d.yes pc ∧ C.Views.Control.Attached f.worker d.no pc then
        return ⟨.choice fetch kind ok h.1 h.2 (← ordinary? f plan pc d.yes i).down (← ordinary? f plan pc d.no i).down⟩
    none
  | _ => none

private def point (f : Member p texts) (plan : AccessPlan p root f.proc) (row : Nat × String) :
    Result (PLift (∃ ins, f.proc.code[row.1]? = some ins ∧ Landing f plan row.1 row.2 ins)) :=
  match f.proc.code[row.1]? with
  | some i => do
    let some spec := landed? f plan row.1 row.2 i | throw "unrecognized projected block"
    return ⟨i,rfl,spec.down⟩
  | none => .error "missing projected block"

structure Body (cfg : Fields p root) (f : Member p texts) where
  plan : AccessPlan p root f.proc
  wide : C.Views.Wide f.worker.params
  widths : (List.range f.proc.code.size).all (fun pc => WordDemand.valid (mask f.worker.vars) plan.stored.get pc f.proc.code[pc]!)
  fields : ∀ pc ∈ List.range f.proc.code.size, BitDemand.Flow.original cfg.read f.proc.decl.name pc f.proc.code[pc]!
  rows : ∀ row ∈ Group.locations f, ∃ ins, f.proc.code[row.1]? = some ins ∧ Landing f plan row.1 row.2 ins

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

theorem Body.atLabel (live : C.Views.Control.Attached f.worker loc pc) : Landing f h.plan pc loc ins := by
  obtain ⟨_,known,at_⟩ := h.rows (pc,loc) (Group.attached site live)
  cases Option.some.inj (site.symm.trans known)
  exact at_

end Vive.Core.Native.ViewC.Projection
