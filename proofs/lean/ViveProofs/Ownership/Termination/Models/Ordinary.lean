-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Steps
import Vive.Core.Reference.Provider.Determinism
import Vive.Core.Reference.Library.Adapter.Cases

/-!
# Finite ordinary executions under an arbitrary native oracle

An ordinary execution chooses every transition using the
serial interpreter. At such an instruction a native response
is impossible. The same run therefore excludes divergence
and fixes the complete result, memory and host state under
every oracle at the same initial configuration.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open ViveProofs.Divergence (Diverges)
open Reference.Machine

theorem ordinary (ran : exec g policy fuel f stack m = .ok (stop,out)) : ¬ Diverges g policy oracle ⟨f,stack,m,h⟩ := by
  intro div
  induction fuel generalizing f stack m with
  | zero => contradiction
  | succ _ ih =>
    obtain ⟨stage,step,more⟩ := Result.bind_ok ran
    cases stage with
    | stop => exact div.noStop step
    | next => exact ih more (div.ordinary step)

theorem deterministic (ran : exec g policy fuel f stack m = .ok (stop,out))
    (run : Provider.Execution g policy oracle f stack m h result mem k) : result = stop ∧ mem = out ∧ k = h :=
  Provider.Execution.agree (two := Provider.closed) (by intro _ _ _ _ _ _ _ _ _ no; contradiction) run (.of_exec ran)

def Receives (g : Checked) (name : String) (args : Slots) (good : Bool → Slots → Prop) :=
  QuietAt g name args ∧ ∀ {b out}, Answered g name args b out → good b out

theorem implements (found : findProc g name = .ok q) (local_ : q.decl.nativeLeaf = none)
    (all : ∀ policy m, ∃ bit out n fuel, exec g policy fuel (frame q args) [] m = .ok (.returned bit out,n) ∧ good bit out) :
    Receives g name args good := by
  constructor
  · rintro σ policy oracle m h ⟨_,hit,_,div⟩
    cases Except.ok.inj (hit.symm.trans found)
    obtain ⟨_,_,_,_,run,_⟩ := all policy m
    exact ordinary run div
  · intro b out reply
    cases reply with
    | native hit leaf => cases Except.ok.inj (hit.symm.trans found); rw [local_] at leaf; contradiction
    | @worker _ policy _ _ m _ _ _ hit _ run =>
      cases Except.ok.inj (hit.symm.trans found)
      obtain ⟨_,_,_,_,ret,ok⟩ := all policy m
      cases (deterministic ret run).1
      exact ok

end ViveProofs.Ownership.Termination.Models
