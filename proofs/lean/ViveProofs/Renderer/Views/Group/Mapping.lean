-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import ViveProofs.Renderer.Views.Group.Separation
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Mapping.Opening

/-! A checked map dispatch consumes the operands of the admitted
    source frame. Replay the ordinary path until the packed worker
    would return, then deliver its public slots and shared heap. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Mapping (Plan Job)
open C.Views.Program (advance ordinary openMap resolve)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)

include typed cur in
private theorem captured {plan : Plan} (c : C.Views.Mapping.Check find f.worker plan)
    (word : plan.binding.captured.isSome → occupiedSlot f pc (plan.guard_.dst+1) .word) :
    ∃ cap, (plan.binding.captured.isSome → f.worker.params.length+4 < cs.size) ∧
      plan.binding.value f.worker.vars cs = some cap := by
  have at_ := c.cap
  unfold C.Views.Mapping.capture at at_
  cases h : plan.binding.captured with
  | none => exact ⟨none,by simp,by simp [C.Views.Mapping.Binding.value,h]⟩
  | some xy =>
    obtain ⟨tmp,var⟩ := xy
    rw [h] at at_
    obtain ⟨_,key,room,_⟩ := at_
    obtain ⟨v,value⟩ := presentWord typed cur (word (by simp [h])) key
    exact ⟨some v,fun _ => cur.storage.physical_bound room,by simp [C.Views.Mapping.Binding.value,h,C.Views.Mapping.readName,key,value]⟩

include typed cur in
theorem mapping (stack : Stack im notes policy scope m f start ks ls)
    (site : f.proc.code[pc]? = some (.step (.cmp .lt (.reg i) (.reg k)) y n)) (hit : f.worker.fetch loc = some (.mapping plan)) (ok : MapCheck f plan i k) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.fallback,cs,m.regions⟩ ls)
      (openMap (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  obtain ⟨inputs,word⟩ := ok.supplies.2 pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1) (by simp [copySite,site])
  let c := ok.route
  obtain ⟨d,u,src,su,enc,has⟩ := presentView typed cur inputs.1
  obtain ⟨e,v,dst,sv,rep,live⟩ := presentView typed cur inputs.2.1
  obtain ⟨count,size⟩ := presentWord typed cur inputs.2.2.1 c.places.size
  obtain ⟨r,rd⟩ := presentWord typed cur inputs.2.2.2.1 c.places.read
  obtain ⟨w,wr⟩ := presentWord typed cur inputs.2.2.2.2 c.places.written
  obtain ⟨cap,space,ready⟩ := captured typed cur c word
  let job : Job := ⟨⟨d,e,count⟩,cap⟩
  have columns : Mapping.Inputs f.worker cs plan job :=
    ⟨⟨src,dst,size,cur.storage.physical_bound c.places.space⟩,space,ready⟩
  have span : Mapping.Window job u v m := ⟨enc,rep,has,live⟩
  have apart : Mapping.Separated plan u v := fun wants =>
    pairAt cur stack hit wants _ _ su (by simpa only [ok.supplies.1 wants] using sv)
  have pick := Mapping.open_ c columns rd wr
  unfold openMap C.Views.Program.guarded
  generalize plan.open? f.worker.vars cs = x at pick ⊢
  cases pick with
  | fallback => exact .standard .same
  | fast fits start allow =>
    let run := plan.finish (resolve unit.definitions) C.Views.Packed.portable job f.worker ⟨loc,cs,m.regions⟩
    obtain ⟨nonzero,out,pass,published⟩ := Mapping.replay (loc:=loc) (ks:=ls) c columns start (Mapping.bounds c fits span) apart allow C.Views.Packed.portable span
    change 0 < run.steps at nonzero
    change C.Views.Program.Passage _ _ run.steps _ _ at pass
    change Mapping.Published _ _ run.result _ at published
    rw [show run.steps = (run.steps-1)+1 by omega] at pass
    have rest := pass.rest
    rw [advance,c.start.1] at rest
    simp only []
    generalize run.result = val at published ⊢
    cases published with
    | invalid => exact .deliver rest .same
    | done equal => exact .deliver rest (stack.delivers equal)

end ViveProofs.Renderer.Views.Group
