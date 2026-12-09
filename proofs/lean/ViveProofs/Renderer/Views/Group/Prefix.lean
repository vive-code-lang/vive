-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Lanes
import ViveProofs.Renderer.Views.Group.Relocate
import ViveProofs.Renderer.Views.Prefix.Dispatch
import Vive.Core.Native.ViewC.Prefix.Inputs

/-! A guarded, in-place prefix reads the occupied cursor, limit,
    descriptor and incoming word. The private temporaries need
    no initial contents. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Core Reference Native ViewC.Group
open C.Views.Program (resolve ordinary openPrefix)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
    {mode : Option (ViewC.Projection.Body cfg f)}

theorem prefixScan (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s cs loc mode)
    (stack : Stack im notes policy scope m f start ks ls)
    (ok : ViewC.Prefix.Ready f pc plan) (enabled : Bool) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.fallback,cs,m.regions⟩ ls)
      (openPrefix (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan enabled) := by
  obtain ⟨d,_,v,_,enc,live⟩ := presentView typed cur ok.view
  obtain ⟨i,ix⟩ := presentWord typed cur ok.cursor ok.shape.pos.2.1
  obtain ⟨z,seed⟩ := presentWord typed cur ok.state ok.shape.pos.2.2.1
  obtain ⟨end_,stop⟩ := stopWord typed cur ok.limit
  have at_ : Prefix.At ok.shape cs d end_ i z := ⟨cur.storage.physical,v,stop,ix,seed⟩
  rcases Prefix.dispatch (loc:=loc) at_ (liveView enc live) ok.result enabled with no | ⟨n,left,right,yes,walk,finish⟩
  · rw [openPrefix,no]
    exact .standard .same
  rw [openPrefix,yes]
  have trail := (walk.pass (find:=resolve unit.definitions) (ks:=ls)).rest
  rw [C.Views.Program.advance,ok.shape.head] at trail
  cases finish with
  | same => cases left <;> exact .deliver trail .same
  | returned eq => exact .deliver trail (stack.delivers eq)

end ViveProofs.Renderer.Views.Group
