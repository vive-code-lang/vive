-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Isolation
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Trace

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Provider.Replay (Request)
open Interference (Member eachGate)
variable {f : Machine.Frame}

theorem beyond (ok : internalGraph p name) (query : Request p f) : Engine.Beyond p name f := by
  constructor
  · intro member
    have child := internalGraph.local_ ok (member.invokes query.site query.found)
    rw [query.native] at child
    cases child
  · intro _ _ _ _ _ loc
    cases query with
    | mk _ _ _ _ _ _ _ _ _ _ site _ found native =>
      cases Option.some.inj (loc.symm.trans site)
      have child := internalGraph.local_ ok ⟨_,.root List.mem_cons_self,found⟩
      rw [native] at child
      cases child

theorem located (ok : outside p) (query : Request p f) : Engine.Located p f := by
  intro q pc fork mem site
  obtain ⟨lo,ro⟩ := Bool.and_eq_true_iff.mp (eachGate.member ok mem site)
  exact ⟨beyond lo query,beyond ro query⟩

theorem independent.outside (ok : independent p) : outside p :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

end ViveProofs.Scheduling.Admission.Dynamic.External
