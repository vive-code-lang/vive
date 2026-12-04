-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.Core.Native.ViewC.Group.Affine
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Views.Affine.Walk

/-! Use the source occupancy certificate at the dispatch label.
    The checked traversal can then replay the entire residual
    passage, delivering its exact frame, continuation and heap. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Affine (Key Loop)
open C.Views.Program (advance ordinary openAffine resolve)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)

include typed cur in
private theorem readyAffine {t : Loop} (check : suppliedGuard f pc t) : Affine.Ready t.toGuard f.worker.vars cs := by
  intro key present
  have at_ := check _ present
  unfold suppliedKey at at_
  cases home : key.home f.worker.vars <;> simp only [home] at at_
  cases key with
  | slot v =>
    obtain ⟨x,read⟩ := presentWord typed cur at_ home
    exact ⟨x,by simp [Key.get,show C.Views.word? _ v = _ from home,read]⟩
  | length v =>
    obtain ⟨d,_,read,_⟩ := presentView typed cur at_
    exact ⟨d.len,by simp [Key.get,C.Views.getView,show C.Views.view? _ v = _ from home,read]⟩

include typed cur in
theorem affine (ok : AffineCheck f pc plan) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.fallback,cs,m.regions⟩ ls)
      (openAffine (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  let frame : C.Views.Frame := ⟨loc,cs,m.regions⟩
  rcases Affine.open_ (readyAffine typed cur ok.supplies) with off|⟨n,on,zero,active⟩
  · simp only [openAffine,off]; exact .standard .same
  · let run := plan.run (resolve unit.definitions) f.worker C.Views.Packed.portable frame n
    obtain ⟨positive,pass⟩ := Affine.passage (ks:=ls) (f:=frame) ok.route active zero
    change 0 < run.steps at positive
    change C.Views.Program.Passage _ _ run.steps _ _ at pass
    rw [show run.steps = (run.steps-1)+1 by omega] at pass
    have rest := pass.rest
    rw [Affine.first ok.route] at rest
    simp only [openAffine,on]
    exact .deliver rest .same

end ViveProofs.Renderer.Views.Group
