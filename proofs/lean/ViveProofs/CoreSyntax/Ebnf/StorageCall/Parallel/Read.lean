-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Plan

/-! Exact syntax and emitted control flow of a physical parallel
    call. Each worker call is resolved against its captured frame. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line Result)
open Vive.Frontend.Header (Resolve)
open Vive.Frontend.Body (appendParallel resolveCall)
open Vive.Frontend (parallelInputs)
open Vive.Source (splitClause Instruction)
open Vive.Core.Result (bind_ok)
open Header (Split splitClause_iff)
namespace Parallel

private def read (resolve : Resolve) (params : List String) (ln : Line) (x : Instruction × Nat) : Result Line :=
  let row := {ln.forTarget (if x.2 < 2 then 0 else 1) with content := x.1}
  match x.1 with
  | .invoke call => resolveCall resolve params row call.target
  | _ => .ok row

private theorem read_iff : read resolve params ln ws = .ok row ↔ Resolved resolve params ln ws row := by
  obtain ⟨ins,i⟩ := ws
  cases ins
  case invoke => exact Children.resolve_iff
  all_goals simp [read,Resolved,eq_comm]

private theorem read_content :
    resolveCall resolve params {ln with content} target =
      (do let line ← resolveCall resolve params ln target; return {line with content}) := by
  unfold resolveCall
  simp only [bind_assoc,pure_bind]

private theorem materialized (h : Layout args w) :
    appendParallel resolve p ln args =
      let q := plan p ln w
      (do return q.emitted (← (q.steps ln.totalFork).zipIdx.mapM (read resolve q.proc.params ln))) := by
  obtain ⟨_,left,right⟩ := h
  unfold appendParallel
  rw [splitClause_iff.mpr left]
  simp only [bind,Except.bind,splitClause_iff.mpr right,Pair.exits,Worker.words]
  simp only [Plan.steps, List.zipIdx, List.mapM_cons, read, Plan.leftCall, Plan.rightCall,
    read_content, plan, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  generalize resolveCall resolve _ (ln.forTarget 0) w.left.name = a
  generalize resolveCall resolve _ (ln.forTarget 1) w.right.name = b
  cases a <;> cases b <;> rfl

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

private theorem Resolved.content (h : Resolved resolve params ln ws row) : row.content = ws.1 := by
  unfold Resolved at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,rfl⟩ := h; rfl
  · cases h; rfl

theorem Produced.content (h : Produced resolve ln p out) :
    out.body.toList.map Line.content = p.proc.body.toList.map Line.content ++ p.steps ln.totalFork ∧
      out.labels = p.labels.reverse ++ p.proc.labels := by
  have route {ws rows} (r : Types.Each (Resolved resolve p.proc.params ln) ws rows) : rows.map Line.content = ws.map Prod.fst := by
    induction r with
    | nil => rfl
    | cons head _ ih => rw [List.map_cons,Resolved.content head,ih,List.map_cons]
  obtain ⟨_,ready,rfl⟩ := h
  simp [Plan.emitted,route ready,List.zipIdx_map_fst]

theorem Produced.words (h : Produced resolve ln p out) :
    out.body.toList.map Line.words = p.proc.body.toList.map Line.words ++ p.routes ln.totalFork ∧
      out.labels = p.labels.reverse ++ p.proc.labels := by
  refine ⟨?_,h.content.2⟩
  have := congrArg (List.map Instruction.words) h.content.1
  simpa [Vive.Core.Line.words,Plan.routes,Function.comp_def] using this

end Parallel

end ViveProofs.CoreSyntax.Ebnf.StorageCall
