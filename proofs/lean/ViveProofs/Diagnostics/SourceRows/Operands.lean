-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Place
import ViveProofs.Diagnostics.SourceRows.Actual

/-! Projected operands may introduce a prelude and rename places in the original operation. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open PlaceOperands

private theorem resolved (source : Source base site) (start : All (Source base) b.before)
    (input : site.words = cmd :: args)
    (ok : (args.zipIdx).foldlM (resolveArg rs d site cmd) (b,[]) = .ok output) :
    All (Source base) output.1.before ∧ Follows site {site with content := placedOp cmd args output.2.reverse :: output.2.reverse} := by
  have state := fold (i := 0) (fun n v => All (Source base) v.1.before ∧ v.2.length = n) ok ⟨start,rfl⟩ (by
    rintro j ⟨slots,names⟩ ⟨token,pos⟩ next ⟨prior,size⟩ step
    obtain ⟨⟨work,name⟩,read,done⟩ := Result.bind_ok step
    cases Except.ok.inj done
    exact ⟨actual source prior read,by simp [size]⟩)
  refine ⟨state.1,Follows.edit _ _ ?_⟩
  intro eq
  obtain ⟨head,empty⟩ := List.cons.inj eq
  have length := state.2
  have zero := congrArg List.length empty
  simp only [List.length_zipIdx,Nat.zero_add] at length
  simp only [List.length_nil,List.length_reverse,length] at zero
  rw [List.length_eq_zero_iff.mp zero,empty] at head
  change cmd = _ at head
  rw [input,head,List.length_eq_zero_iff.mp zero]

private theorem relocated (cmd dst : String) (suffix : List String) (site : Line) :
    Follows site {site with content := cmd :: dst :: suffix} :=
  .new ⟨rfl,by simp [Line.words,Vive.Source.Instruction.words]⟩

private theorem resolvePlaces (source : Source base site) (start : All (Source base) b.before)
    (ok : PlaceOperands.resolvePlaces records d site b = .ok pair) :
    All (Source base) pair.1.before ∧ Follows site pair.2 := by
  cases resolvePlaces_cases ok with
  | same => exact ⟨start,.refl _⟩
  | projection => exact ⟨start,relocated ..⟩
  | destination hit => exact ⟨(placed hit).symm ▸ start,.refl _⟩
  | operands src ran => exact resolved source start src ran

theorem operation (source : Source base site) (start : All (Source base) b.before)
    (ok : PlaceOperands.operation records d site b = .ok pair) :
    All (Source base) pair.1.before ∧ Follows site pair.2 := by
  obtain ⟨_,_,placed,opened⟩ := PlaceOperands.operation_cases ok
  obtain ⟨prior,same⟩ := resolvePlaces source start placed
  cases opened
  · exact ⟨prior,same⟩
  · refine ⟨All.push.mpr ⟨prior,?_⟩,same.trans (relocated ..)⟩
    exact (source.follows same).accepts _ rfl (by simp [introduced,Line.words,Vive.Source.Instruction.words])
  · refine ⟨?_,same.trans (relocated ..)⟩
    simp only [Builder.fieldRef]
    split
    · exact prior
    · exact All.push.mpr ⟨prior,(source.follows same).accepts _ rfl
        (by simp [introduced,Line.words,Vive.Source.Instruction.words,FieldProjection.words])⟩

/-- Normalizing a projected path preserves the location of its parent. -/
theorem normalized (d : Proc) (prior : All (Source base) lines) :
    All (Source base) (PlaceOperands.finish d b lines).decl.body := by
  simp only [PlaceOperands.finish,Id.run,pure]
  split
  · exact prior
  intro line member
  obtain ⟨site,used,eq⟩ := Array.mem_map.mp member
  subst line
  apply (prior site used).follows
  repeat' first | exact .refl _ | exact relocated .. | split

end ViveProofs.Diagnostics.SourceRows
