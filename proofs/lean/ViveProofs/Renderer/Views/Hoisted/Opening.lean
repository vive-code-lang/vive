-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Hoisted.Region
import ViveProofs.Renderer.Views.Iteration.State
import ViveProofs.Renderer.Views.Ordinal.Activation
import ViveProofs.Renderer.Views.Group.Preheader

/-! A setter evaluates the complete trip and span predicate
    and stores its Boolean result in the private C suffix.
    Successful activation establishes the source ordinal invariant. -/
namespace ViveProofs.Renderer.Views.Hoisted
open Vive Core Reference Native ViewC.Group Native.ViewC.Hoisted Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)

include typed cur in
theorem set (ready : ViewC.Hoisted.Ready f pc o) (fetch : f.worker.fetch loc = some (.mark o))
    (here : C.Views.Control.Attached f.worker o.target pc) :
    ∃ out, o.run f.worker.vars cs = some out ∧ Current im notes policy scope m f start pc s out o.target mode := by
  obtain ⟨width,within,guard⟩ := ready
  obtain ⟨k,run_⟩ := Renderer.Views.Preheader.computed typed cur guard
  obtain ⟨retains,flag⟩ := written cur.storage.physical o.slot k.isSome
  have edge : o.target ∈ (C.Views.Block.mark o).targets := .head _
  refine ⟨_,by simp [C.Views.Hoisted.Set.run,run_],Iteration.updated cur width retains here within (cur.retain fetch edge rfl) cur.typed cur.history
    (carryExtent cur.gates fetch edge rfl) (Loans.stay fetch edge cur.pins)
    (.mark fetch (Running.set fetch cur.live cur.frameWidth flag ?_))⟩
  intro on r eq
  obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp on
  have parsed := r.parsed
  rw [←eq] at parsed
  obtain ⟨x,y,opened⟩ := Ordinal.opened typed cur guard (Renderer.Views.Preheader.entered run_) parsed
  exact ⟨x,y,v,opened⟩

end ViveProofs.Renderer.Views.Hoisted
