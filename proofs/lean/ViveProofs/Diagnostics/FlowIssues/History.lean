-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Visit

/-! The full failing worklist history, its final diagnostic and uniqueness. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow
open Vive.Analysis.Worklist (Run Visitor Front)

private theorem last {f : Visitor α σ} (run : Run f input state history result) (ends : result = .error why) :
    ∃ before final, history = before ++ [final] ∧
      (∀ x ∈ before, ∃ output, f x.input x.rest x.state = .ok output) ∧
      f final.input final.rest final.state = .error why := by
  induction run with
  | empty => contradiction
  | failed fail =>
    cases Except.error.inj ends
    exact ⟨[],_,rfl,by simp,fail⟩
  | step ok _ ih =>
    obtain ⟨heads,tail,rfl,earlier,err⟩ := ih ends
    refine ⟨_ :: heads,tail,rfl,?_,err⟩
    intro x member
    rcases List.mem_cons.mp member with rfl|inc
    · exact ⟨_,ok⟩
    · exact earlier x inc

/-- All preceding visits succeeded. The last frontier carries the
    incoming edge, remaining work and the exact tables at rejection. -/
structure First (c : Config) (summary : Summary α) (entry : Live) (msg : String) where
  previous : List (Visit α)
  issue : Visit α
  cause : Cause
  run : Run (visit c summary) [initial c entry] (empty c.code.size) (previous ++ [issue]) (.error msg)
  passed : ∀ x ∈ previous, ∃ out, visit c summary x.input x.rest x.state = .ok out
  failed : Problem.at_ c issue cause
  shown : msg = display c.scope.decl issue.input.1 cause

theorem First.ofRun (bad : Run (visit c summary) [initial c entry] (empty c.code.size) history (.error msg)) :
    Nonempty (First c summary entry msg) := by
  obtain ⟨previous,site,rfl,pass,failed⟩ := last bad rfl
  obtain ⟨why,reason,shown⟩ := (visit_iff c summary site).mp failed
  exact ⟨⟨previous,site,why,bad,pass,reason,shown⟩⟩

theorem First.unique (x : First c summary entry a) (y : First c summary entry b) :
    x.previous = y.previous ∧ x.issue = y.issue ∧ x.cause = y.cause ∧ a = b := by
  obtain ⟨ordered,stop⟩ := x.run.unique y.run
  have same : x.issue = y.issue := by simpa using congrArg List.getLast? ordered
  have older := x.failed
  rw [same] at older
  exact ⟨by simpa using congrArg List.dropLast ordered,same,Problem.unique older y.failed,Except.error.inj stop⟩

end ViveProofs.Diagnostics.FlowIssues
