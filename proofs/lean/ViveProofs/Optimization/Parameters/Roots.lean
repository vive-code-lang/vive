-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Prepared
import ViveProofs.Typing.Producer.Roots

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

open ViveProofs.Typing.Producer (Selection selection_pruned selection_reused)
open Vive.Core.Typing

theorem files (src : Vive.Compiler.fromFiles fs configure = .ok p) : All p := by
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  exact checked src

private theorem retained (ok : All p) (pick : Selection p q) : All q := by
  intro x mem
  obtain ⟨y,found,eq⟩ := pick.worker x mem
  have same := congrArg CheckedProc.graph eq
  change y.graph = x.graph at same
  rw [←same]
  rw [Checked.findProc?_eq] at found
  exact ok y (List.mem_of_find?_eq_some found)

theorem roots (ok : All p) (sel : p.specializeRoots rs = .ok (graph,index)) : All graph := by
  rcases ViveProofs.Typing.Producer.Images.stages sel with empty | ⟨_,reuse⟩ | ⟨_,_,_,_,_,_,accept,prune⟩
  · intro x mem; simp [empty] at mem
  · exact retained ok (selection_reused reuse)
  · exact retained (rechecked accept) (selection_pruned (KeyLower.ConcreteImage.recheck_unique _ accept) prune)

theorem selected (ok : All p) (sel : p.prepareRoots root = .ok (graph,index)) : All graph := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact roots ok ((Surface.RootSelection.singleton_iff p root).mpr sel)

open BitDemand.Calls (Lowered formals)

/-- From submitted files through root specialization and native
preparation, every join in the selected graph forwards its demanded
bits to the value carried by each original incoming edge. -/
theorem emitted (src : Vive.Compiler.fromFiles sources configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,named))
    (ran : Native.Lowering.prepare graph root stem watch fresh boundary layout inputPlan bounds opts separate imports abi = .ok out)
    (names : ViveProofs.Optimization.WordFacts.Feedback.Unique out.graph) :
    let fs := formals out.graph root opts {lookup := imports,isCallback := abi.isCallback}
    ∃ policy, Lowered out root fs policy ∧ ∀ q ∈ out.graph.procs, AtJoin policy fs q :=
  prepared (selected (files src) sel) ran names

end ViveProofs.Optimization.Parameters
