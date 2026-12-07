-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Callback
import Vive.Core.Optimize.Elision.Provider

namespace Vive.Compiler.Rendered.Callbacks
open Core Reference Reference.Provider

/-- Each return retains the original descriptors. The callback may have
    edited the bytes they name, including on refusal. -/
def ReturnsContext (p : Checked) (d : Proc) (q : CheckedProc) : Prop :=
  ∀ {σ : Type} {oracle : Oracle σ} {policy args tail m h ok slots mem k},
    CapturedLoans d args (callbackArgs args tail) →
    FrameOccupancy.Composition.Inputs p.records q.decl (callbackArgs args tail) →
    Execution p policy oracle (Machine.frame q (callbackArgs args tail)) [] m h (.returned ok slots) mem k →
    CapturedLoans d args slots

private def covers (plan : InputPlan) (d : Proc) (q : CheckedProc) :=
  (List.range d.callbackPrefix).all fun i =>
    !(d.args[i]?.any (·.ty.isLoanDescriptor)) ||
      (i < q.decl.args.length && (plan.getD q.decl.name []).contains i)

private def internalOnly (p : Checked) (plan : InputPlan) :=
  p.procs.all fun q => q.decl.nativeLeaf.isNone || (plan.getD q.decl.name []).isEmpty

private theorem retained (cb : Callback p d q) (claimed : covers plan d q)
    (internal : internalOnly p plan) (checked : InputPlan.retention p plan) : ReturnsContext p d q := by
  intro σ oracle policy args tail m h ok slots mem k entry supplied ran i slot index found view
  have kept := List.all_eq_true.mp claimed i (List.mem_range.mpr index)
  simp [found,view,List.contains_iff_mem] at kept
  let grant : Supply := fun proc _ _ _ => plan.getD proc.name [] = []
  have external : Supplies p oracle grant := by
    intro name callee leaf hit native _ _ _ _ _ _
    have empty := List.all_eq_true.mp internal callee (List.mem_of_find?_eq_some (resolved hit))
    simpa [native,grant] using empty
  have agrees : plan.Agrees grant := by
    intro proc _ _ _ empty j pos
    simp [show plan.getD proc.name [] = [] from empty] at pos
  obtain ⟨_,path,_⟩ := ran.history external
  have member : q ∈ p.procs := List.mem_of_find?_eq_some (Checked.findProc?_eq p _ ▸ cb.found)
  have same := (InputPlan.retained_at checked agrees).source member path i kept.2
  have inside : i < (callbackArgs args tail).size := supplied.arity ▸ kept.1
  rw [entrySlots,Array.getElem?_append_left inside] at same
  rw [← entry index found view,CallInventory.value_eq_join,CallInventory.value_eq_join,same]

/-- Search ordinary code for retained positions and check every step.
    A native callee receives no credit for returning a descriptor. -/
def returnsContext (cb : Callback p d q) : Result (PLift (ReturnsContext p d q)) := do
  if empty : d.callbackPrefix = 0 then
    return ⟨by simp [ReturnsContext, CapturedLoans, empty]⟩
  let ordinary := {p with procs := p.procs.filter (·.decl.nativeLeaf.isNone)}
  let plan := ByteInputs.index (ByteInputs.build ordinary)
  if ok : covers plan d q ∧ internalOnly p plan ∧ InputPlan.retention p plan then
    return ⟨retained cb ok.1 ok.2.1 ok.2.2⟩
  throw ("cannot prove retained callback descriptors for " ++ q.decl.name)

end Vive.Compiler.Rendered.Callbacks
