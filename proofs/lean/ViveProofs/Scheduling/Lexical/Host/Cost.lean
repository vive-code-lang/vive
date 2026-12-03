-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Layout.Retained
import ViveProofs.HostEntry.Budget.Host

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open ViveProofs.HostEntry.Budget (Cost cost_iff)
open ViveProofs.Scheduling.Admission (Origin)

variable {α : Type} [Origin α] {src : Result α}

/-- A lexical result determines one sharp threshold in the actual
    host runner. Every budget below it gives the runner's fuel
    diagnostic, and every budget from it on gives this report. -/
theorem cost (c : Certificate src compiled name target nominal) (standard : c.standard)
    (inputs : nominal → accepted (src.map Origin.program) name xs) :
    (∃ n, interpret (src.map Origin.program) name xs n policy = some result) ↔
      (∃ n, Cost compiled target xs policy result n) := by
  rw [←cost_iff]
  exact (public_given c standard inputs).symm

theorem Layout.cost (c : Layout.Verified source p name nominal) (inputs : nominal → accepted (.ok (Borrowed.Program.catalog source)) name xs) :
    (∃ n, Layout.interpret source name xs n policy = some result) ↔
      (∃ n, Cost (.ok p) name xs policy result n) := by
  rw [←cost_iff]
  exact (Layout.interpreted c inputs).symm

end ViveProofs.Scheduling.Lexical.Host
