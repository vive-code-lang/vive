-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Plan

/-! Exact syntax and emitted control flow of a physical parallel
    call. Each worker call is resolved against its captured frame. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line Result)
open Vive.Frontend.Header (Resolve)
open Vive.Frontend.Body (appendParallel resolveCall)
open Vive.Frontend (parallelInputs)
open Vive.Source (splitClause)
open Vive.Core.Result (bind_ok)
open Header (Split splitClause_iff)
namespace Parallel

private def read (resolve : Resolve) (params : List String) (ln : Line) (ws : List String) : Result Line :=
  let row := {ln with content:=ws}
  if let "call"::target::_ := ws then resolveCall resolve params row target else .ok row

private theorem read_iff : read resolve params ln ws = .ok row ↔ Resolved resolve params ln ws row := by
  unfold read Resolved
  split
  · exact Children.resolve_iff
  · simp [eq_comm]

private theorem materialized (h : Layout args w) :
    appendParallel resolve p ln args =
      let q := plan p ln w
      (do return q.emitted (← (q.routes ln.totalFork).mapM (read resolve q.proc.params ln))) := by
  obtain ⟨_,left,right⟩ := h
  unfold appendParallel
  rw [splitClause_iff.mpr left]
  simp only [bind,Except.bind,splitClause_iff.mpr right,Pair.exits,Worker.words]
  rfl

private theorem inputs (h : appendParallel resolve p ln args = .ok q) : ∃ w, Layout args w := by
  unfold appendParallel at h
  obtain ⟨⟨left,rest⟩,a,h⟩ := bind_ok h
  obtain ⟨⟨right,exits⟩,b,h⟩ := bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i both leftOnly rightOnly neither missed
  rcases left with _|⟨l,xs⟩
  · contradiction
  rcases right with _|⟨r,ys⟩
  · contradiction
  exact ⟨⟨⟨l,xs⟩,⟨r,ys⟩,both,leftOnly,rightOnly,neither,missed⟩,rest,splitClause_iff.mp a,splitClause_iff.mp b⟩

private theorem result_iff (h : Layout args w) :
    appendParallel resolve p ln args = .ok out ↔ Produced resolve ln (plan p ln w) out := by
  rw [materialized h]
  dsimp only
  simp only [Header.bind_iff,Types.each_iff,read_iff,pure,Except.pure,Except.ok.injEq,Produced,eq_comm (a:=out)]

theorem append_iff : appendParallel resolve p ln args = .ok q ↔ ∃ w, Layout args w ∧ Produced resolve ln (plan p ln w) q := by
  constructor
  · intro h
    obtain ⟨w,lay⟩ := inputs h
    exact ⟨w,lay,(result_iff lay).mp h⟩
  · rintro ⟨_,lay,h⟩
    exact (result_iff lay).mpr h

private theorem Resolved.words (h : Resolved resolve params ln ws row) : row.words = ws := by
  unfold Resolved at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h; rfl
  · cases h; rfl

theorem Produced.words (h : Produced resolve ln p out) :
    out.body.toList.map Line.words = p.proc.body.toList.map Line.words ++ p.routes ln.totalFork ∧
      out.labels = p.labels.reverse ++ p.proc.labels := by
  have route {ws rows} (r : Types.Each (Resolved resolve p.proc.params ln) ws rows) : rows.map Line.words = ws := by
    induction r with
    | nil => rfl
    | cons head _ ih => rw [List.map_cons,Resolved.words head,ih]
  obtain ⟨_,ready,rfl⟩ := h
  simp [Plan.emitted,route ready]

end Parallel

end ViveProofs.CoreSyntax.Ebnf.StorageCall
