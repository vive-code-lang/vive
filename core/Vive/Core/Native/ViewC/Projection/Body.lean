-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Projection.Mask
import Vive.Core.Native.ViewC.Group.Primitive
import Vive.Core.Native.ViewC.Group.Division
import Vive.Core.Native.ViewC.Group.Order
import Vive.Core.Native.ViewC.Iteration.Reload
import Vive.Core.Native.ViewC.Group.Fields
import Vive.Core.Native.ViewC.Group.Scalars
import Vive.Certification.Traversal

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


inductive Step (projected : Bool) (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | primitive (h : Group.Primitive projected f plan pc loc ins b) : Step projected f plan pc loc ins b
  | division (spec : Group.Divides plan.stored pc projected f.worker q r x y yes no t) :
      Step projected f plan pc loc (.step (.divmod q r x y) yes no) (.calculation (.division t))
  | cached (alias : Iteration.Alias f pc loc b original) (ok : Group.Primitive projected f plan pc loc (.step op y n) original) :
      Step projected f plan pc loc (.step op y n) b
  | iteration (valid : Iteration.Step f pc loc ins b) : Step projected f plan pc loc ins b

def At (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) :=
  ∃ b, Group.plain b ∧ f.worker.fetch loc = some b ∧ Step true f plan pc loc i (C.Views.Control.target b)

def conditional (b : Block) := b matches .preheader _ | .capacity _

inductive Landing (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (loc : String) (i : Instr) : Prop where
  | direct (h : At f plan pc loc i)
  | choice (fetch : f.worker.fetch loc = some b) (kind : conditional b) (ok : Group.Choice root f pc i b d)
      (y : C.Views.Control.Attached f.worker d.yes pc) (n : C.Views.Control.Attached f.worker d.no pc)
      (yes : At f plan pc d.yes i) (no : At f plan pc d.no i)
  | prefixScan (fetch : f.worker.fetch loc = some (.prefixScan t)) (ready : Native.ViewC.Prefix.Ready f pc t)
      (here : C.Views.Control.Attached f.worker t.fallback pc) (at_ : At f plan pc t.fallback i)
  | opening (fetch : f.worker.fetch loc = some (.opening op)) (ok : Iteration.Ready f pc op)
      (y : C.Views.Control.Attached f.worker op.gate.yes pc) (n : C.Views.Control.Attached f.worker op.gate.no pc)
      (yes : At f plan pc op.gate.yes i) (no : At f plan pc op.gate.no i)

section
variable (f : Member p texts) (plan : AccessPlan p root f.proc) (pc : Nat) (ins : Instr)

def step? (projected : Bool) (loc : String) (b : Block) : Option (PLift (Step projected f plan pc loc ins b)) :=
  match ins,b with
  | .step (.divmod q r x y) a n,.calculation (.division t) =>
    if ok : Group.Divides plan.stored pc projected f.worker q r x y a n t then some ⟨.division ok⟩ else none
  | i,b => do
    if let some h := Group.checkPrimitive projected f plan pc loc i b then return ⟨.primitive h.down⟩
    if let some h := Iteration.check? f pc loc i b then return ⟨.iteration h.down⟩
    match i with
    | .step op y n => do
      let ⟨original,valid⟩ ← Iteration.alias? f pc loc b
      let step_ ← Group.checkPrimitive projected f plan pc loc (.step op y n) original
      return ⟨.cached valid step_.down⟩
    | _ => none

private def ordinary? (loc : String) (site := f.lookup loc) :
    Option (PLift (At f plan pc loc ins)) :=
  let ⟨row,fetch⟩ := site
  match row with
  | none => none
  | some b => do
    if simple : Group.plain b then
      return ⟨b,simple,fetch,(← step? f plan pc ins true loc (C.Views.Control.target b)).down⟩
    none

private def branches (loc yes no : String)
    (proof : C.Views.Control.Attached f.worker yes pc → C.Views.Control.Attached f.worker no pc →
      At f plan pc yes ins → At f plan pc no ins → Landing f plan pc loc ins) :
    Option (PLift (Landing f plan pc loc ins)) := do
  if h : C.Views.Control.Attached f.worker yes pc ∧ C.Views.Control.Attached f.worker no pc then
    return ⟨proof h.1 h.2 (← ordinary? f plan pc ins yes).down (← ordinary? f plan pc ins no).down⟩
  none

private def landed? (loc : String) : Option (PLift (Landing f plan pc loc ins)) :=
  let ⟨row,fetch⟩ := f.lookup loc
  match row with
  | none => none
  | some (.opening op) => do
    let ready ← Iteration.ready? f pc op
    branches f plan pc ins loc op.gate.yes op.gate.no (.opening fetch ready.down)
  | some (.prefixScan t) => do
    if h : C.Views.Control.Attached f.worker t.fallback pc then
      return ⟨.prefixScan fetch (← Native.ViewC.Prefix.check f pc t) h (← ordinary? f plan pc ins t.fallback).down⟩
    none
  | some b => do
    if kind : conditional b then
      let ⟨d,ok⟩ ← Group.choice? f plan.words pc ins b
      branches f plan pc ins loc d.yes d.no (.choice fetch kind ok)
    else return ⟨.direct (← ordinary? f plan pc ins loc ⟨some b,fetch⟩).down⟩

end

private def point (f : Member p texts) (plan : AccessPlan p root f.proc) (row : Nat × String) :
    Result (PLift (∃ ins, f.proc.code[row.1]? = some ins ∧ Landing f plan row.1 row.2 ins)) :=
  match f.proc.code[row.1]? with
  | some i => do
    let some spec := landed? f plan row.1 i row.2 | throw "unrecognized projected block"
    return ⟨i,rfl,spec.down⟩
  | none => .error "missing projected block"

structure Body (cfg : Fields p root) (f : Member p texts) where
  plan : AccessPlan p root f.proc
  wide : C.Views.Wide f.worker.params
  width : WordDemand.ValidMask (mask f.worker.vars) plan.stored.get
  intact : Certification.Every f.proc.code (BitDemand.Flow.original cfg.read f.proc.decl.name)
  rows : ∀ row ∈ Group.locations f, ∃ ins, f.proc.code[row.1]? = some ins ∧ Landing f plan row.1 row.2 ins

def inspect (cfg : Fields p root) (f : Member p texts) (plan : AccessPlan p root f.proc) : Option (Body cfg f) := do
  guard (f.worker.vars.any (·.word32))
  let storage := mask f.worker.vars
  if wide : C.Views.Wide f.worker.params then
    if widths : WordDemand.ValidMask storage plan.stored.get then
      if fields : Certification.Every f.proc.code (BitDemand.Flow.original cfg.read f.proc.decl.name) then
        let rows ← (Certification.all (point f plan) (Group.locations f)).toOption
        return ⟨plan,wide,widths,fields,rows.down⟩
  none

theorem Body.atLabel (h : Body cfg f) (site : f.proc.code[pc]? = some ins)
    (live : C.Views.Control.Attached f.worker loc pc) : Landing f h.plan pc loc ins := by
  obtain ⟨_,known,at_⟩ := h.rows (pc,loc) (Group.attached site live)
  cases Option.some.inj (site.symm.trans known)
  exact at_

end Vive.Core.Native.ViewC.Projection
