-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Profile
import ViveProofs.CoreSyntax.StorageOp.Prepared.Stages

/-! Empty expansions in the three source-body passes preserve
    every line at its original PC and install an empty call table. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Prepared (Stages)

private theorem noBlock (h : Unchanged d.body) (ok : Check.Dispatch.expand s d pc ln = .ok blocks)
    (mem : ln ∈ d.body) : blocks = #[] :=
  Except.ok.inj (ok.symm.trans (CoreSyntax.Dispatch.skipped (h ln mem).indexed))

private theorem dispatch (h : Unchanged d.body) (run : Check.dispatch s d = .ok q) : q = d := by
  unfold Check.dispatch at run
  simp only [Std.Range.forIn'_eq_forIn'_range',bind_pure] at run
  apply Result.forIn'_inv run (· = d) rfl
  intro pc _ prev _ same step
  obtain ⟨_,op,step⟩ := Result.bind_ok step
  have empty := noBlock h (Check.atSource_ok op) (Array.getElem_mem _)
  cases empty
  cases step
  exact same

private theorem matching (h : Unchanged d.body) : Check.matchCalls rs scope d = .ok (d,{}) := by
  have off : d.body.any (fun l => l.words.head? == some "match call") = false :=
    Array.any_eq_false.mpr (fun _ fit => by simp [(h _ (Array.getElem_mem fit)).matching])
  simp [Check.matchCalls,off,pure,Except.pure]

private theorem ready (h : Unchanged d.body) (fields : d.priorityFields? = none) : Check.Elaboration.prepare p scope methods d {} = .ok {decl := d} := by
  simp [Check.Elaboration.prepare,Check.Elaboration.prepareWithLabels,h.prepare fields,pure,Except.pure]

theorem input (s : Stages p scope methods d out) (h : Unchanged d.body) (fields : d.priorityFields? = none) : s.input = {decl := d} := by
  have first := s.calls
  rw [dispatch h s.dispatch,matching h] at first
  obtain ⟨sel,args⟩ := Prod.mk.inj (Except.ok.inj first.symm)
  have final := s.prepare
  rw [sel,args,ready h fields] at final
  exact Except.ok.inj final.symm

end ViveProofs.CoreSyntax.StorageOp.Original
