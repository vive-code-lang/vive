-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Buffers
import Vive.Core.Check.OperandTypes.Sparse
import Vive.Core.Check.Resolve.Storage

/-! Compaction and indexed storage retain their checked element type. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem Matched.compactElem (m : Matched d g) : Ensures (fun t => g.ty i = .compact t) (Check.compactElem d i) := by
  simp only [Check.compactElem,m.ty]
  split <;> first | exact ensures_throw _ | apply (ensures_pure _).mpr; assumption

theorem Matched.storage (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup records g.records) : Ensures (Typing.HasOperands g) (resolveStorageOp records d words) := by
  unfold resolveStorageOp
  split
  · simpa using m.sparse tickets origin lookup
  apply through m.buffers
  intro op typed_
  split <;> simp only [ensures_bind,ensures_pure] <;> intros <;> exact typed_

theorem Matched.compact (m : Matched d g) (tickets : RootNames d g)
    (origin : d.decl.layoutSite = g.caller.layoutSite) (lookup : SameLookup records g.records) :
    Ensures (Typing.HasOperands g) (resolveCompactOp records d words) := by
  opcodeCases resolveCompactOp
  case fallback => exact m.storage tickets origin lookup
  all_goals operandsOf m
    (Check.bufferSlot => apply through m.bufferSlot; rintro _ ⟨_,_,_⟩)
    (Check.bufferElem => apply through m.bufferElem; intro _ _)
    (Check.compactElem => apply through m.compactElem; intro _ _)
  all_goals directOperands

end Vive.Core.Check.OperandScope
