-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Issued
import ViveProofs.Concurrency.External.Active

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
open ViveProofs.Concurrency.External (resume applied)

variable {poll : Poller σ} {a : Activation}

def resumeWith {a : Activation} (q : Request p a.frame) (w : World) (reply : Option Effect × σ) :=
  applied (resume a w q.positions q.parents q.yes q.no) reply

/-- At an issued request, the actual selected turn delivers the
    poller's exact result, including a wait or a diagnostic. -/
theorem submitted (q : Request p a.frame) (linked : Linked p d poll) :
    take d p cfg policy i (w,h) (.active a) bits =
      (poll q.leaf q.values w.memory h).map (resumeWith q w) := by
  have ask := ViveProofs.Concurrency.External.uses (a := a) (w := w) (cfg := cfg) (policy := policy)
    (tick := i) (admit := fun _ => bits 0) q.site q.prepared q.found q.native d h
  rw [←linked q.found q.native]
  exact ask

end ViveProofs.Scheduling.Admission.Dynamic.External
