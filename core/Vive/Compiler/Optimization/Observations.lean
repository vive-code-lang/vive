-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Graph

namespace Vive.Compiler.Optimization
open Core Reference

private def unpreserved : Thunk CallFrame.Plan := Thunk.pure {}

/-- Reconstruct facts about values written within a worker. A caller
can supply initial tag facts in addition to the written values. -/
def observedAt (records : List Record) (b : CheckedProc) (initial : Tags.Table) (seed : Correspondence.Frame.Homes.Facts := []) : Sites :=
  let table := Thunk.mk fun _ => Tags.tracker.inferWith unpreserved b initial Tags.join
  (Information.track b unpreserved seed (.pure #[]) (some table)).site records b

private theorem sized (h : Analysis.Visit (RawStep b policy) s pc slots) :
    Analysis.Visit (CallFrame.SizedStep unpreserved.get b policy) s pc slots := by
  induction h with
  | entry => exact .entry
  | next prior step ih =>
    refine .next ih ⟨?_,(RawStep.size (.next prior step)).trans (RawStep.size prior).symm⟩
    cases step with
    | jump site => exact .jump site
    | op site ran => exact .op site ran
    | scheduled site data => exact .scheduled site data
    | denied site why => exact .denied site why
    | windowRefused site => exact .call site false (by intros; rfl)
    | call site ok vals =>
      apply CallFrame.Step.call site ok
      intro i kept
      apply Range.call_other
      intro used
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp used
      have same := List.all_eq_true.mp kept (i,j) (List.mem_zipIdx_iff_getElem?.mpr hit)
      simp [unpreserved] at same
      have member := same.1
      change ({} : CallFrame.Plan).contains (_,j,ok) = true at member
      simp at member

theorem observations (path : Analysis.Visit (RawStep b policy) start pc s)
    (arity : start.size = b.decl.slots.length) (init : Tags.Held initial start)
    (words : Correspondence.Frame.Homes.Holds seed start) : Holds (observedAt records b initial seed pc) s := by
  have size := (RawStep.size path).trans arity
  have held := sized path
  have facts := (WordFlow.onVisitState held arity words).2
  exact ⟨⟨#[],Tags.matched (Tags.tracker.onVisitWith held arity init Tags.joined) size⟩,
    facts.words, Loans.onVisit held arity, facts.cells,
    Intervals.onVisit held words,facts.fields,WordGuards.valid path arity⟩

open Visibility in
theorem unmasked (eq : Agree [] s t) : s = t := by
  apply Array.ext_getElem?
  intro j
  simpa [Agree,Hidden.view,Visibility.project,Hidden.visible] using congrArg (fun slots : Slots => slots[j]?) eq

end Vive.Compiler.Optimization
