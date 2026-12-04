-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Scenario

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Denials)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals)
open Vive.Compiler.Correspondence.Tasks.History (hosted_log)
open Vive.Runtime.Service (RunOptions)
open Interleaving

def choose (id : Option String) : Votes := fixed id.toList

namespace Catalog
variable (c : Catalog src compiled root target nominal) {id : Option String} {driver : Hosted.Driver σ}

def Total (policy : RunPolicy) (xs : Actuals) (mem : Memory) :=
  ∀ missing, Pattern c.keys missing → Terminates src root policy missing xs mem

def Time (id : Option String) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (n : Nat) :=
  ∀ ticks, Stops (c.frozen id cfg policy xs mem ticks) ↔ n ≤ ticks.length

theorem frozen_iff :
    Stops (c.frozen id cfg policy xs mem ticks) ↔ Stops (c.run driver cfg policy host xs mem (choose id) ticks) :=
  trial_iff (c := c.original) (mask := Mask.all id.toList) c.closed

theorem turns (hit : id ∈ c.choices) (ok : c.assumptions xs mem)
    (source : Terminates src root policy (c.caseKeys id) xs mem) : ∃ n, c.Time id cfg policy xs mem n :=
  Instance.turns (c.instances id hit) (ok id hit) source

end Catalog

end ViveProofs.Scheduling.Admission
