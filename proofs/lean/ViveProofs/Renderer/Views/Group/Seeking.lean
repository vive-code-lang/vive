-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.Rows
import ViveProofs.Renderer.Views.Seeking.Capture
import ViveProofs.Renderer.Views.Group.Lanes
import Vive.Core.Native.ViewC.Seeking.Inputs

/-! After one ordinary lap, the next physical invocation of
    the prelude skips exactly one fewer byte. Both invocations
    continue at the same test with identical complete slots. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (resolve ordinary advance openSeeking charge Passage)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)

include typed cur in
theorem seeking (ok : ViewC.Seeking.Ready f pc plan) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.direct,cs,m.regions⟩ ls)
      (openSeeking (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  let get := resolve unit.definitions
  let w := f.worker
  let host := C.Views.Packed.portable
  let cost := C.Views.Seeking.cost w plan
  obtain ⟨a,v,view,_,enc,back⟩ := presentView typed cur ok.inputs.1
  obtain ⟨i,got⟩ := presentWord typed cur ok.inputs.2.1 ok.shape.valid.1
  obtain ⟨limit,hi⟩ := stopWord typed cur ok.inputs.2.2.1
  obtain ⟨key,needle⟩ := stopWord typed cur ok.inputs.2.2.2
  have h : Seeking.At ok.shape cs a i limit key := ⟨⟨cur.storage.physical,got,hi,view,by simp⟩,needle⟩
  have ready : Lanes.Readable a m.regions := by
    intro j ix
    have valid : j.toNat < v.length := enc.length ▸ (UInt64.lt_iff_toNat_lt.mp ix)
    rw [enc.read (Backed.live back valid) valid]; rfl
  rcases Seeking.captured h ready with zero | ⟨n,out,x,bound,fit,load,accepted,first,next⟩
  · rw [openSeeking,zero]; exact .standard .same
  let final := C.Views.Frame.mk plan.direct out m.regions
  let resume := charge final (ordinary get w final ls) cost n
  let initial := C.Views.Frame.mk plan.direct cs m.regions
  let mid := C.Views.Frame.mk plan.head (Seeking.written ok.shape cs x (i+1)) m.regions
  have once : Passage get host cost (.go w initial ls) (.go w mid ls) :=
    Lanes.path h.toAt bound fit load (Seeking.chosen h accepted) ok.shape.steps
  have invoked : advance get w mid ls = resume := by
    unfold w mid
    simp only [C.Views.Program.advance,ok.head,openSeeking,next]
    rfl
  have last : Passage get host 1 (.go w mid ls) resume := by
    refine .step ?_ ?_
    · intro site eq
      change f.worker.fetch plan.head = _ at eq
      rw [ok.head] at eq
      cases eq
    · change Passage _ _ _ (advance get w mid ls) _
      rw [invoked]; exact .done
  have whole : Passage get host (cost+1) (.go w initial ls) resume := by
    rw [Nat.add_comm]
    exact once.then_ last
  have trace : Passage get host cost (ordinary get w initial ls) resume := by
    rw [←Lanes.opens ok.shape.steps]
    exact whole.rest
  rw [openSeeking,first]
  exact .deliver trace .same

end ViveProofs.Renderer.Views.Group
