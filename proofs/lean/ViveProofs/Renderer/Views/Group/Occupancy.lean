-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Occupancy
import ViveProofs.Renderer.Views.Group.States

/-! The reached source frame supplies a value with the recorded
    shape. Recover its materialized C scalar or view descriptor. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open FrameOccupancy.Composition (Shaped)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)

include typed cur in
theorem fromMask (x : occupiedSlot f pc k tag) : ∃ v, s[k]? = some (some v) ∧ Shaped p.records tag v := by
  let g := Core.Typing.env p f.proc.decl notes.plan
  let frame := (Typed.context notes f.proc pc).frame
  have real := cur.typed.physical
  have recorded := (Typed.site typed cur.typed.position.reached).2.1
  have width : frame.size = f.proc.decl.slots.length := by simpa [frame,Core.Typing.env] using real.width
  have small : k < frame.size := width.symm ▸ x.1
  have idx : (frame[k]!,k) ∈ frame.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [small,getElem!_pos frame k small])
  have mark := (recorded.2.2.2.2 _ idx).2.1
  have live : Core.Typing.occupied frame[k]! := mark.symm.trans x.2.1
  obtain ⟨v,val,kind⟩ := (real.slot k).get live
  have fits : k < s.size := real.size.symm ▸ small
  refine ⟨v,by rw [Array.getElem?_eq_getElem fits,←getElem!_pos s k fits,val],?_⟩
  simpa only [Core.Typing.env,Core.Typing.Env.ty,Core.Typing.Env.slot,List.getElem?_toArray,x.2.2] using kind

theorem visible {mode : Option (ViewC.Projection.Body cfg f)} (slot : C.Views.word? f.worker.vars dst = some k) :
    (representedBy mode s)[k]? = s[k]? := by
  cases mode with
  | none => rfl
  | some _ => exact Projection.wide (wide slot).2

theorem operandExists (pr : Option (ViewC.Projection.Body cfg f)) (a : readArg s arg = .ok v) :
    ∃ w, readArg (representedBy pr s) arg = .ok w := by
  cases pr with
  | none => exact ⟨v,a⟩
  | some _ => exact ⟨_,WordDemand.project_read _ a⟩

include cur in
theorem Current.wideWord (slot : C.Views.word? f.worker.vars dst = some k) (read : readArg s (.reg k) = .ok x) :
    C.Views.readWord cs k = some x :=
  cur.storage.wideWord slot (readArg_reg_iff.mpr ((visible slot).trans (readArg_reg_iff.mp read)))

include typed cur in
theorem presentWord (x : occupiedSlot f pc k .word) (slot : C.Views.word? f.worker.vars dst = some k) : ∃ b, C.Views.readWord cs k = some b := by
  obtain ⟨_,val,kind⟩ := fromMask typed cur x
  cases kind with
  | @word x => exact ⟨x,by simp [C.Views.readWord,cur.storage.atWord ((visible slot).trans val) (.inr (C.Views.named_word slot))]⟩

include typed cur in
theorem presentView (x : occupiedSlot f pc k .bytes) :
    ∃ d v, C.Views.readView cs k = some d ∧ s[k]! = some (.byteView v) ∧ Encodes d v ∧ Backed m v := by
  obtain ⟨_,val,kind⟩ := fromMask typed cur x
  cases kind with | @bytes v => ?_
  have copied : (representedBy mode s)[k]? = some (some (.byteView v)) := by
    cases mode with
    | none => exact val
    | some _ => simp [representedBy,Projection.represented,WordDemand.project,WordDemand.projectCell,val]
  obtain ⟨_,get,holds⟩ := cur.storage.paired copied (by intro _ eq; cases eq)
  cases holds with
  | view enc live => exact ⟨_,_,by simp [C.Views.readView,get],by simp [CallInventory.value_eq_join,val],enc,live⟩

end ViveProofs.Renderer.Views.Group
