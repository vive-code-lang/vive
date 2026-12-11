-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame
import Vive.Core.Typing.Operands

namespace Vive.Core

theorem ObjectShape.selectWindow_within (made : selectWindow rs parent child path = .ok pr) :
    pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size := by
  suffices h : Result.Ensures (fun p : Projection =>
      p.offset + p.count * p.layout.size ≤ p.parent.layout.size) (selectWindow rs parent child path) from
    (by unfold Result.Ensures at h; exact h pr made)
  simp only [selectWindow]
  repeat' first
    | intro _
    | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
    | assumption
    | contradiction
    | split

theorem ObjectShape.projection_within (made : projection rs parent child path = .ok pr) :
    pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size :=
  selectWindow_within made

namespace Typing

/-- Projection reads a live parent. An exclusive child also requires
    the parent to be available, and any declared child root must cover it. -/
theorem projection_access (ok : Reads g f (.object (.project dst src idx pr))) :
    Holds f src true ∧ Available f dst ∧ (forgettable (g.slot dst) ∨ Holds f dst false) ∧
      From g f dst (.exact src none) ∧
      ((g.ty dst).isExclusiveView → Available f src) := by
  have read := ok.2.1 (.address,src) (by cases idx <;> exact .head _)
  have write := ok.2.1 (.write,dst) (by cases idx <;> exact .tail _ (.head _))
  have fresh := write.1
  simp [Access,partitioned] at fresh
  exact ⟨read.1,fresh.1,fresh.2,write.2 rfl (.exact src none) (.head _)⟩

/-- A well-typed projection stays within one parent element. Even through a
    declared root the child retains its immediate parent. Refusal writes nothing. -/
theorem projection_custody (typed : Object g (.project dst src idx pr)) :
    pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size ∧
    updates g f (.object (.project dst src idx pr)) true = [(dst, .borrowed src none)] ∧
    updates g f (.object (.project dst src idx pr)) false = [] := by
  obtain ⟨view,_,_,made⟩ := typed
  constructor
  · have exactResult (x : Result ObjectShape.Projection) (hit : x.toOption = some pr) : x = .ok pr := by
      cases x <;> cases hit; rfl
    exact ObjectShape.selectWindow_within (exactResult _ made)
  have window : (g.ty dst).isWindow := view
  cases idx <;>
    change [(dst, issued g dst (.exact src none))] = _ ∧ [] = ([] : List (Nat × SlotState)) <;>
    simp [issued,window]

end Typing
end Vive.Core
