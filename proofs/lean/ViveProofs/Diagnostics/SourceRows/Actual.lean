-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Introduced

/-! A projected actual may introduce a borrow or a read at the referring site. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open PlaceOperands

private theorem exposed {b : Builder} (ok : b.expose records d root = .ok pair) :
    pair.1.before = b.before := by
  unfold Builder.expose at ok
  repeat' first
    | cases Except.ok.inj ok; rfl
    | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok
    | contradiction

theorem placed {b : Builder} (ok : b.place records d root path = .ok pair) :
    pair.1.before = b.before := by
  unfold Builder.place at ok
  apply fold (i := 0) (fun _ v => v.1.before = b.before) ok rfl
  rintro _ ⟨work,idx⟩ key out keep step
  obtain ⟨_,_,step⟩ := Result.bind_ok step
  obtain ⟨_,expose,step⟩ := Result.bind_ok step
  cases Except.ok.inj step
  exact (exposed expose).trans keep

private theorem fieldRows (source : Accepts holds site.location) (start : All holds b.before)
    (ok : PlaceOperands.fieldActual records d site b token formal copy = .ok pair) :
    All holds pair.1.before := by
  unfold PlaceOperands.fieldActual at ok
  repeat' first
    | (cases Except.ok.inj ok
       first
         | exact start
         | exact All.push.mpr ⟨start,source _ rfl (by simp [introduced,Line.words,Vive.Source.Instruction.words])⟩
         | rw [placed work]; exact start)
    | obtain ⟨_,work,ok⟩ := Result.bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok
    | contradiction

theorem actualRows (source : Accepts holds site.location) (start : All holds b.before)
    (ok : PlaceOperands.actual records d site b token formal copy = .ok pair) :
    All holds pair.1.before := by
  simp only [PlaceOperands.actual,pure_bind] at ok
  repeat' first
    | exact fieldRows source start ok
    | (cases Except.ok.inj ok
       exact All.push.mpr ⟨start,source _ rfl (by simp [introduced,Line.words,Vive.Source.Instruction.words])⟩)
    | split at ok

theorem actual (source : Source base site) (start : All (Source base) b.before)
    (ok : PlaceOperands.actual records d site b token formal copy = .ok pair) :
    All (Source base) pair.1.before := actualRows source.accepts start ok

end ViveProofs.Diagnostics.SourceRows
