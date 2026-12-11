-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Expressions
import ViveProofs.Effects.Generation.Application

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

@[effect_steps] theorem bindOutcomeFields_records (t names v) : Records False (bindOutcomeFields t names v) := by
  unfold bindOutcomeFields
  preserves_scopes

@[effect_steps] theorem hostPath_records (e) : Records False (hostPath e) := by
  unfold hostPath
  preserves_scopes

@[effect_steps] theorem matchArmAnchor_records (names e) : Records False (matchArmAnchor names e) := by
  unfold matchArmAnchor
  preserves_scopes

@[effect_steps] theorem matchResultAnchor_records (t ty arms) : Records False (matchResultAnchor t ty arms) := by
  unfold matchResultAnchor
  preserves_scopes

@[effect_steps] theorem projected_records (e expected v) : Records False (projected e expected v) := by
  unfold projected
  preserves_scopes

theorem indexValue_records (e) {value} (h : Records False value) : Records False (indexValue e value) := by
  unfold indexValue
  preserves_scopes

theorem windowBound_records (env e) {value} (h : Records False value) :
    Records False (windowBound env e value) := by
  unfold windowBound
  preserves_scopes

private theorem arm_records {arms : Array (Token × Array Token × Token × Expr)} (v : Var)
    (arm : {x // x ∈ arms})
    (ih : ∀ result tag names marker e, (tag,names,marker,e) ∈ arms → Records False (Elaboration.expression e (some result))) :
    Records False (Elaboration.expression arm.val.2.2.2 (some v)) := by
  obtain ⟨⟨tag,names,marker,e⟩,mem⟩ := arm
  exact ih _ _ _ _ _ mem

private theorem readers :
    (∀ e ctx, Records False (expression e ctx)) ∧
    (∀ e ctx, Records False (expressionCore e ctx)) ∧
    (∀ keyword value arms expected, Records False (matchExpr keyword value arms expected)) ∧
    (∀ e, Records False (place e)) ∧
    (∀ env e, Records False (plainPlace env e)) ∧
    (∀ t a b, Records False (binaryExpr t a b)) := by
  apply expression.mutual_induct
    (fun e ctx => Records False (expression e ctx))
    (fun e ctx => Records False (expressionCore e ctx))
    (fun keyword value arms expected => Records False (matchExpr keyword value arms expected))
    (fun e => Records False (place e))
    (fun env e => Records False (plainPlace env e))
    (fun t a b => Records False (binaryExpr t a b))
  all_goals intros
  all_goals first
    | unfold Elaboration.expression
    | unfold expressionCore
    | unfold matchExpr
    | unfold place
    | unfold plainPlace
    | unfold binaryExpr
  all_goals try simp only [*, Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat' first
      | with_reducible apply generate_records
      | with_reducible apply indexValue_records
      | with_reducible apply windowBound_records
      | with_reducible apply branches_no_scope
      | scope_step
  all_goals first
    | exact arm_records _ _ (by assumption)
    | solve_by_elim only [*]

@[effect_steps] theorem expression_records (e ctx) : Records False (expression e ctx) :=
  readers.1 e ctx

@[effect_steps] theorem place_records (e) : Records False (place e) := readers.2.2.2.1 e

@[effect_steps] theorem hostCapture_records (e) : Records False (hostCapture e) := by
  unfold hostCapture
  preserves_scopes

end ViveProofs.Effects.Generation
