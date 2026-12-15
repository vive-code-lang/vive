-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Native.ViewC.Group.Rectangle
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Rectangle.Open

/-! Position the initial cursors and length tests at the
    reached source frame. All interchanged or tiled stores
    produce the same heap as the ordinary label passage. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (advance ordinary openRectangle resolve)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
include typed cur

private theorem variable_ (h : suppliedKey f pc (.slot v)) : ∃ n, C.Views.Rectangle.word v f.worker.vars cs = some n := by
  unfold suppliedKey C.Views.Affine.Key.home at h
  cases key : C.Views.word? f.worker.vars v <;> simp only [key] at h
  obtain ⟨n,read⟩ := presentWord typed cur h key
  exact ⟨n,by simp [C.Views.Rectangle.word,C.Views.Affine.Key.get,key,read]⟩

private theorem viewPort (h : suppliedPort f pc write port) :
    Rectangle.Available f.worker.vars cs m.regions write port := by
  cases port with
  | none => exact ⟨_,rfl,by simp⟩
  | some a =>
    cases key : C.Views.view? f.worker.vars a.view write <;> simp [suppliedPort,key] at h
    obtain ⟨v,src,read,_,enc,live⟩ := presentView typed cur h
    exact ⟨v,by simp [C.Views.Rectangle.port,C.Views.getView,key,read],fun _ => ByteCopy.lives enc live (by simp)⟩

theorem rectangle (ok : RectangleCheck f pc plan) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.fallback,cs,m.regions⟩ ls)
      (openRectangle (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  obtain ⟨idx,rows,cols,src,dst⟩ := ok.supplies
  have r : Rectangle.Ready plan f.worker.vars cs m.regions :=
    ⟨cur.storage.size,variable_ typed cur idx,variable_ typed cur rows,variable_ typed cur cols,
      viewPort typed cur src,viewPort typed cur dst⟩
  let frame : C.Views.Frame := ⟨loc,cs,m.regions⟩
  rcases Rectangle.opened (f:=frame) (ks:=ls) ok.route r with off|⟨j,k,dest,on,run,pass⟩
  · unfold frame at off
    simp only [openRectangle,off]; exact .standard .same
  · have rest := pass.rest
    have first := ok.route.labels.1
    unfold C.Views.Rectangle.gate at first
    simp only [advance,first] at rest
    unfold frame at on run
    simp only [openRectangle,C.Views.Program.guarded,on,run,Nat.add_sub_cancel]
    exact .deliver rest .same

end ViveProofs.Renderer.Views.Group
