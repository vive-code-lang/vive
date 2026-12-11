-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Application
import ViveProofs.Scheduling.Scope.Usage.Match
import ViveProofs.Scheduling.Scope.Usage.Binary
import ViveProofs.Scheduling.Scope.Usage.Operands

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open scoped ViveProofs.Scheduling.Scope.Usage

private theorem call_checks (t : Token) (xs : Array Expr)
    (value : ∀ a ∈ xs, ∀ ctx, Checks (ofExpr a) (Elaboration.expression a ctx))
    (pick : ∀ a ∈ xs, Checks (ofExpr a) (place a)) :
    Checks (ofExpr (.call t xs)) (expressionCore (.call t xs) ctx) := by
  rw [call_paths,expressionCore]
  exact generate_checks value pick

set_option maxHeartbeats 500000 in
private theorem readers :
    (∀ e ctx, Checks (ofExpr e) (Elaboration.expression e ctx)) ∧
    (∀ e ctx, Checks (ofExpr e) (expressionCore e ctx)) ∧
    (∀ keyword value arms expected, Checks (ofExpr (.matchValue keyword value arms)) (matchExpr keyword value arms expected)) ∧
    (∀ e, Checks (ofExpr e) (place e)) ∧
    (∀ env e, Checks (ofExpr e) (plainPlace env e)) ∧
    (∀ t a b, Checks (ofExpr (.binary t a b)) (binaryExpr t a b)) := by
  apply Elaboration.expression.mutual_induct
    (fun e ctx => Checks (ofExpr e) (Elaboration.expression e ctx))
    (fun e ctx => Checks (ofExpr e) (expressionCore e ctx))
    (fun keyword value arms expected => Checks (ofExpr (.matchValue keyword value arms)) (matchExpr keyword value arms expected))
    (fun e => Checks (ofExpr e) (place e))
    (fun env e => Checks (ofExpr e) (plainPlace env e))
    (fun t a b => Checks (ofExpr (.binary t a b)) (binaryExpr t a b))
  all_goals intros
  all_goals first
    | (with_reducible apply wraps; assumption)
    | (with_reducible apply field_checks; assumption)
    | (with_reducible apply call_checks <;> assumption)
    | (with_reducible apply match_checks <;> assumption)
    | (with_reducible apply place_checks <;> assumption)
    | (with_reducible apply field_place <;> assumption)
    | (with_reducible apply index_place <;> assumption)
    | (with_reducible apply window_place <;> assumption)
    | (with_reducible apply propagates_uses; assumption)
    | (with_reducible apply binary_checks <;> first | assumption | (intro h; unfold short at h; first | assumption | contradiction))
    | unfold plainPlace
    | unfold expressionCore
  all_goals try dsimp only
  all_goals first
    | assumption
    | (with_reducible apply Checks.after <;> first | assumption | preserve)
    | skip
  all_goals try simp only [ofExpr, *, Bool.false_eq_true,↓reduceIte]
  all_goals repeat' first | assumption | usage_step
  all_goals preserve

/-- Every expression elaborated by the production solver accounts
    for its live names on every ordinary lexical path, including
    short-circuiting, match arms and postfix propagation. -/
theorem expression (e : Expr) (ctx : Option Var := none) : Checks (ofExpr e) (Elaboration.expression e ctx) :=
  readers.1 e ctx

theorem place (e : Expr) : Checks (ofExpr e) (Elaboration.place e) :=
  readers.2.2.2.1 e

end ViveProofs.Scheduling.Scope.Usage
