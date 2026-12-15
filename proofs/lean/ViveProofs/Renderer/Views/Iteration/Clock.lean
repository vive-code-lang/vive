-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Iteration.Reload
import ViveProofs.Renderer.Views.Iteration.Test
import ViveProofs.Renderer.Views.Steps

/-! The parsed C lap test selects the same branch as the
    reference comparison, including its last failing visit. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Native.ViewC.Iteration Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open C.Views.Iteration (clock)
variable {pass : Bool}

private theorem tested (cmp : Cmp) (a b : UInt64) : (cmp.edge pass).holds a.toNat b.toNat ↔ cmp.eval a b = pass := by
  cases cmp <;> cases pass <;> simp [IR.Cmp.edge,IR.Cmp.eval,IR.WordRelation.holds,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_inj] <;> omega

private theorem flip {r : IR.WordRelation} : r.holds a b ↔ r.flip.holds b a := by
  cases r <;> simp [IR.WordRelation.holds,IR.WordRelation.flip] <;> omega

include cur in
theorem goes (at_ : Selected f loc pc region) (same : ViewC.Iteration.test region pc cmp pass a b)
    (run_ : runOp policy s m (.cmp cmp a b) = .ok effect) :
    Follows (.branch clock (C.label (if pass then y else n)) (C.label (if pass then n else y)))
      f.worker.vars m cs y n (display mode effect) (some ⟨f.worker.params.length,f.worker.vars⟩) := by
  obtain ⟨x,left,more⟩ := Result.bind_ok run_
  obtain ⟨v,right,done⟩ := Result.bind_ok more
  cases done
  obtain ⟨entry,i,u,w,k,h⟩ := cur.ordinals.counted region at_.1 cur.live at_.2.1
  obtain ⟨j,last⟩ := h.opened.finalTest
  have row := Renderer.Views.Ordinal.ordinal region.audit h.opened last h.size h.path
  have bits := h.cells at_.2.2.1
  obtain ⟨pre,norm⟩ := Bool.and_eq_true_iff.mp same
  have pre_ : region.spec.trip.postTest = false := by simpa using pre
  have holds : (cmp.edge pass).holds x.toNat v.toNat ↔ i < k.toNat := by
    rcases Bool.or_eq_true_iff.mp norm with order | order
    · exact compare h.opened pre_ last row order left right
    · exact flip.trans (compare h.opened pre_ last row order right left)
  rw [tested] at holds
  have iv : i.toUInt64.toNat = i := by
    have := k.toNat_lt
    have le := row.through
    have eq := last.ordinal
    simp [pre_] at eq
    have upper : i < 2^64 := Nat.lt_of_le_of_lt (eq.symm ▸ le) k.toNat_lt
    exact UInt64.toNat_ofNat_of_lt' upper
  have pos := loaded (bits 0 i.toUInt64 rfl)
  have count := loaded (bits 1 k rfl)
  have lt := (asWord pos).lt (asWord count)
  have take : C.Views.test (C.Views.lookup f.worker.vars cs) clock = some (decide (cmp.eval x v = pass)) := by
    have obs := condition lt
    simpa [clock,UInt64.lt_iff_toNat_lt,iv,holds] using obs
  refine ⟨cs,?_,cur.storage,.refl⟩
  rw [C.Views.Block.eval,take]
  cases pass <;> cases cmp.eval x v <;> rfl

end ViveProofs.Renderer.Views.Iteration
