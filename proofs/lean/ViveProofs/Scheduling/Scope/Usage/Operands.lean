-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Place
import ViveProofs.Scheduling.Scope.Usage.Choices

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open scoped ViveProofs.Scheduling.Scope.Usage

theorem wraps (ok : Checks (ofExpr e) (expressionCore e desired)) :
    Checks (ofExpr e) (Elaboration.expression e desired) := by
  unfold Elaboration.expression
  cases desired <;> repeat' first | exact ok | usage_step


theorem propagates_uses (arg : Checks (ofExpr e) (Elaboration.expression e)) :
    Checks (ofExpr (.propagate t e)) (expressionCore (.propagate t e) desired) := by
  rw [ofExpr]
  unfold expressionCore
  dsimp only
  simp only [bind_pure,pure_bind]
  repeat' first
    | with_reducible apply Checks.followed arg
    | with_reducible apply Checks.after Checks.propagate
    | exact arg
    | usage_step

theorem field_place (root : Checks (ofExpr e) (place e)) :
    Checks (ofExpr (.field e t)) (plainPlace env (.field e t)) := by
  rw [ofExpr,plainPlace]
  repeat' first | exact root | usage_step

theorem index_place (root : Checks (ofExpr e) (place e)) (idx : Checks (ofExpr pos) (Elaboration.expression pos)) :
    Checks (ofExpr (.index e t pos)) (plainPlace env (.index e t pos)) := by
  rw [ofExpr,plainPlace]
  repeat' first | exact root | exact index_checks idx | usage_step

theorem window_place (root : Checks (ofExpr e) (place e)) (a : Checks (ofExpr lo) (Elaboration.expression lo))
    (b : Checks (ofExpr hi) (Elaboration.expression hi)) :
    Checks (ofExpr (.window e t lo hi)) (plainPlace env (.window e t lo hi)) := by
  rw [ofExpr,plainPlace]
  repeat' first
    | with_reducible exact root
    | with_reducible exact window_checks a
    | with_reducible exact window_checks b
    | usage_step

end ViveProofs.Scheduling.Scope.Usage
