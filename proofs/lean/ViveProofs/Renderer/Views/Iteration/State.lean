-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Iteration.Laps
import ViveProofs.Renderer.Views.Group.States
import ViveProofs.Renderer.Views.Motion.Retains

/-! Changing only the local lap and memo cells preserves the
    reference frame and every public memory observation. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Native.ViewC.Iteration Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)

include cur in
theorem updated (arity : f.proc.decl.slots.length ≤ f.worker.vars.length) (retains : Motion.Retains f.worker.vars cs out)
    (here : C.Views.Control.Attached f.worker dst j) (within : withinFrame f dst)
    (memos : Motion.Recorded f.motion.plan f.worker dst cs)
    (act : Typed.Active p root notes policy f.proc start j s) (seen : StagedPath p policy f.proc start j s)
    (gate : Allowed (f.under dst) start) (pins : Loans.Pinned f.worker dst cs)
    (ordinal : Renderer.Views.Ordinal.Tracking f.proc f.worker policy dst j s out) :
    Current im notes policy scope m f start j s out dst := by
  have width : s.size = f.proc.decl.slots.length := by
    obtain ⟨args,ins,eq⟩ := cur.received
    simp [cur.history.frame_size,eq,entrySlots,Proc.slots,ins.arity]
  have kept : Motion.Recorded f.motion.plan f.worker dst out := by
    apply Renderer.Motion.moved _ memos
    intro p mem
    simp only [C.Views.Motion.store,C.Views.readWord,retains.ordinary _ (within p mem)]
  exact ⟨cur.member,gate,cur.received,here,act,seen,retains.pinned pins,retains.normalized cur.normalized,
    retains.storage (width ▸ arity) cur.storage,(fun _ _ h => cur.permits _ _ (retains.footprint h)),ordinal,kept⟩

end ViveProofs.Renderer.Views.Iteration
