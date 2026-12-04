-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Groups.Duration
import ViveProofs.Scheduling.Admission.Horizon

namespace ViveProofs.Scheduling.Admission.Groups
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Runtime.Service (RunOptions)

namespace Catalog
variable {α : Type} [Origin α] {src : Result α} (c : Catalog src compiled root target nominal selection)

/-- Measure every subset of the lexical grants along one schedule. -/
def horizon (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (ticks : List Nat) :=
  latest (c.allMasks.map (fun j => measure c.original cfg policy xs mem ticks (mask j)))

theorem horizon_iff (fit : aligned c.worker xs) (valid : c.assumptions xs m) :
    c.horizon cfg policy xs m ticks = some n ↔ c.Maximum cfg policy xs m n ∧ n ≤ ticks.length :=
  limit_iff (time := c.time cfg policy xs m) fun j hit _ => (c.cases j hit).measure_iff fit (valid j hit)

end Catalog

end ViveProofs.Scheduling.Admission.Groups
