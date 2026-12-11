-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.BufferOps

namespace Vive.Core.Check.OperandScope
open Result

theorem Matched.bufferElem (m : Matched d g) : Ensures (fun t => g.ty i = .buf t) (Check.bufferElem d i) := by
  unfold Check.bufferElem
  simp only [m.ty]
  split
  · apply (ensures_pure _).mpr; assumption
  exact ensures_throw _

theorem Matched.bufferSlot (m : Matched d g) : Ensures (fun i => i < g.slots.size ∧ ∃ t, g.ty i = .buf t) (Check.bufferSlot d n) := by
  unfold Check.bufferSlot
  apply through m.checkedIndex
  rintro i ⟨hi,_⟩
  apply through m.bufferElem
  intro t ty
  exact (ensures_pure _).mpr ⟨hi,t,ty⟩

theorem Matched.buffers (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveBufferOp d words) := by
  opcodeCases resolveBufferOp
  all_goals typedReads m
    (Check.bufferSlot => apply through m.bufferSlot; rintro _ ⟨_,_,_⟩)
    (Check.bufferElem => apply through m.bufferElem; intro _ _)
  all_goals apply operands
  all_goals try dsimp only [Typing.Shape]
  all_goals try simp_all [m.ty]
  all_goals repeat' first | assumption | rfl | constructor

end Vive.Core.Check.OperandScope
