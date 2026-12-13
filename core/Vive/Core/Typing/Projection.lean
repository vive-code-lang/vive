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
    the field to be available, and any declared child root must cover the parent. -/
theorem projection_access (ok : Reads g f (.object (.project dst src idx pr))) :
    Holds f src true ∧ Available f dst ∧ (forgettable (g.slot dst) ∨ Holds f dst false) ∧
      From g f dst (.exact src none) ∧
      ((g.ty dst).isExclusiveView → pr.range.available f src) := by
  have read := ok.2.1 (.address,src) (by cases idx <;> exact .head _)
  have write := ok.2.1 (.write,dst) (by cases idx <;> exact .tail _ (.head _))
  have fresh := write.1
  simp [Access,partitioned] at fresh
  exact ⟨read.1,fresh.1,fresh.2,write.2 rfl (.exact src (some (.range pr.range))) (.head _)⟩

/-- A well-typed projection stays within one parent element. Even through a
    declared root the child retains its immediate parent. Refusal writes nothing. -/
theorem projection_custody (typed : Object g (.project dst src idx pr)) :
    pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size ∧
    updates g f (.object (.project dst src idx pr)) true = [(dst, .borrowed src (some (.range pr.range)))] ∧
    updates g f (.object (.project dst src idx pr)) false = [] := by
  obtain ⟨view,_,_,made⟩ := typed
  constructor
  · have exactResult (x : Result ObjectShape.Projection) (hit : x.toOption = some pr) : x = .ok pr := by
      cases x <;> cases hit; rfl
    exact ObjectShape.selectWindow_within (exactResult _ made)
  have window : (g.ty dst).isWindow := view
  cases idx <;>
    change [(dst, issued g dst (.exact src (some (.range pr.range))))] = _ ∧ [] = ([] : List (Nat × SlotState)) <;>
    simp [issued,window]

/-- If either field is editable, the access judgment excludes every
    overlap with the previously lent interval. -/
theorem projection_separate {k : Nat} (ok : Reads g f (.object (.project dst src idx pr)))
    (held : f[k]? = some (.borrowed src (some (.range prior))))
    (edit : (g.ty dst).isExclusiveView ∨ (g.ty k).isExclusiveView) :
    prior.apart pr.range := by
  let loan := SlotState.borrowed src (some (.range prior))
  have found : f.toList[k]? = some loan := by simpa [loan] using held
  rcases edit with creating | existing
  · have ready := (projection_access ok).2.2.2.2 creating
    exact FieldRange.available_iff.mp ready loan (List.mem_of_getElem? found) (.head _)
  · have rule := ok.2.2.1.1.resolve_left (by simp [restoresOctets])
    have selected := rule (loan,k) (List.mem_zipIdx_iff_getElem?.mpr found) existing
      (.address,src) (by cases idx <;> exact .head _) rfl (.head _)
    exact selected.2

end Typing
end Vive.Core
