-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Bindings

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open scoped ViveProofs.Scheduling.Scope.Usage

def ordinary : Stmt → Prop
  | .bind .. | .assign .. | .store .. | .unpack .. | .assignField .. | .capture .. | .usingOwner .. => True
  | _ => False

set_option maxHeartbeats 500000 in
theorem simple (h : ordinary st) : Controls (command st) (check st top) := by
  cases st <;> simp only [ordinary] at h <;> try contradiction
  all_goals
    simp only [command,ofStmt,check,Elaboration.statement,bind_pure,pure_bind]
    apply Checks.controls
    · repeat' statement_step
    · yields

end ViveProofs.Scheduling.Scope.Usage
