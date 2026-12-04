-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Assignment
import ViveProofs.Scheduling.Admission.Dynamic.External.Progress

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
variable {poll : Poller σ}

def Arranged (p : Checked) (poll : Poller σ) :=
  outside p = true ∨ (NoErrors poll ∧ Portable poll ∧ ∃ r, shared p r ∧ Cooperate poll r)

namespace Arranged
variable (law : Arranged p poll)
include law

theorem effects : outside p ∨ Portable poll := law.imp_right (·.2.1)
theorem errors : outside p ∨ NoErrors poll := law.imp_right (·.1)

theorem stable_ (tree : Hosted.Visits src p names policy q args t)
    (base : Independent (action p cfg policy) (m,bits) (job t)) :
    Independent ((engine poll).action p cfg policy) (m,bits,host) (job t) := by
  rcases law with outer | ⟨_,port,r,match_,joint_⟩
  · exact stable outer tree base
  · exact shared.stable match_ joint_ port tree base

end Arranged

end ViveProofs.Scheduling.Admission.Dynamic.External
