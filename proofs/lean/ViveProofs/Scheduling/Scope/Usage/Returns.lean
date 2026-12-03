-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Bindings
import ViveProofs.Scheduling.Scope.Transfers

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

theorem returned (site : Site) (v : Option Expr) : Controls (command (.ret site v)) (check (.ret site v) top) := by
  cases v
  all_goals
    simp only [command,ofStmt,check,Elaboration.statement,bind_pure,pure_bind]
    apply Checks.closed
    · repeat' first
        | with_reducible apply Checks.followed (Relates.discard (expr ..))
        | with_reducible apply Checks.after Checks.return_
        | statement_step
    · simp

theorem transferred (token : Token) : Controls (command (.transfer token)) (check (.transfer token) top) := by
  intro s t flag ran
  obtain ⟨_,exit_,rfl,rfl⟩ := Scope.transfer_iff.mp ran
  have brk : transfer token ≠ .next := by unfold transfer; split <;> decide
  refine ⟨⟨.refl,fun _ => Balanced.exit ?_ brk⟩,?_⟩
  · intro input
    rcases input with live | bad | bad
    · exact owed_empty (exit_ live)
    · contradiction
    · unfold transfer at bad; split at bad <;> cases bad
  · rintro ⟨_,_,done⟩
    exact (brk done).elim

end ViveProofs.Scheduling.Scope.Usage
