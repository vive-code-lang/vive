-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Arrangement
import ViveProofs.Scheduling.Admission.Dynamic.External.Service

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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)

open Vive.Core.Native.ScalarC.Hosted (Catalog)
open Vive.C.Scalar.Foreign (Words)

namespace WordService
variable {send : Service σ}

theorem portable (send : Service σ) : Portable (poll frames send) := by
  intro leaf args m host n
  cases leaf <;> try rfl
  case external name =>
    simp only [poll]
    cases frames name
    · rfl
    rename_i ps
    dsimp only
    cases send name (Native.ScalarC.Hosted.arguments ps args) host with
    | mk r x => cases r <;> rfl

theorem arrangement (h : shared p r) (ok : Cooperate (poll frames send) r) : Arranged p (poll frames send) :=
  .inr ⟨fun _ _ _ _ => WordService.ok ..,portable _,r,h,ok⟩

/-- Only one subtree at each fork sends word requests.
    The supplier may maintain arbitrary shared state. -/
def alone (p : Checked) := shared p fun _ _ => false

theorem lone (h : alone p) (g : Generator σ) : Arranged p (build frames g) :=
  arrangement h (fun _ _ bad => by cases bad)

end WordService

end ViveProofs.Scheduling.Admission.Dynamic.External
