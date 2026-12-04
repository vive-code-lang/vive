-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Duration
import ViveProofs.Scheduling.Admission.Groups.Horizon

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Vive.Runtime.Service (RunOptions)
open Interleaving

namespace Certificate
variable (c : Certificate src compiled root target nominal) {d : Hosted.Driver σ}

/-- Measure the worst path using one probe schedule per grant pattern. -/
abbrev horizon := c.groups.horizon

/-- A probe returns the sharp threshold exactly when its schedule
    reaches that length. The measured number applies to the actual
    graph with its shared workers and arbitrary host decisions. -/
theorem measured_iff (fits : aligned c.worker xs) (valid : c.assumptions xs m) :
    c.horizon cfg policy xs m ticks = some n ↔ c.Deadline d cfg policy h xs m n ∧ n ≤ ticks.length := by
  rw [horizon,c.groups.horizon_iff (c.fits.mp fits) valid]
  constructor
  · rintro ⟨max_,le⟩
    exact ⟨c.sharp fits max_,le⟩
  · rintro ⟨bound,le⟩
    have complete := (c.total_iff valid).mpr ⟨fits,n,bound⟩
    obtain ⟨k,max_⟩ := c.groups.duration (cfg := cfg) valid (c.complete_iff.mp complete)
    have eq := (c.sharp fits max_).unique bound
    exact ⟨eq ▸ max_,le⟩

end Certificate

end ViveProofs.Scheduling.Admission.Paths
