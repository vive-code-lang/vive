-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Expressions
import ViveProofs.Inference.Persistence.Calls

/-! All six mutually recursive expression readers refine the incoming
    model on successful return, including places and nested calls. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

@[infer_steps] theorem bindOutcomeFields_keeps (t names v) : Preserving (bindOutcomeFields t names v) := by
  unfold bindOutcomeFields
  retains_types

@[infer_steps] theorem hostPath_keeps (e) : Preserving (hostPath e) := by
  unfold hostPath
  retains_types

@[infer_steps] theorem matchArmAnchor_keeps (names e) : Preserving (matchArmAnchor names e) := by
  unfold matchArmAnchor
  retains_types

@[infer_steps] theorem matchResultAnchor_keeps (t ty arms) : Preserving (matchResultAnchor t ty arms) := by
  unfold matchResultAnchor
  retains_types

@[infer_steps] theorem projected_keeps (e expected v) : Preserving (projected e expected v) := by
  unfold projected
  retains_types

theorem indexValue_keeps (e) {value} (h : Preserving value) : Preserving (indexValue e value) := by
  unfold indexValue
  retains_types

theorem windowBound_keeps (env e) {value} (h : Preserving value) :
    Preserving (windowBound env e value) := by
  unfold windowBound
  retains_types

private theorem arm_keeps {arms : Array (Token × Array Token × Token × Expr)} (v : Var)
    (arm : {x // x ∈ arms})
    (ih : ∀ result tag names marker e, (tag,names,marker,e) ∈ arms → Preserving (Elaboration.expression e (some result))) :
    Preserving (Elaboration.expression arm.val.2.2.2 (some v)) := by
  obtain ⟨⟨tag,names,marker,e⟩,mem⟩ := arm
  exact ih _ _ _ _ _ mem

private theorem readers :
    (∀ e ctx, Preserving (expression e ctx)) ∧
    (∀ e ctx, Preserving (expressionCore e ctx)) ∧
    (∀ keyword value arms expected, Preserving (matchExpr keyword value arms expected)) ∧
    (∀ e, Preserving (place e)) ∧
    (∀ env e, Preserving (plainPlace env e)) ∧
    (∀ t a b, Preserving (binaryExpr t a b)) := by
  apply expression.mutual_induct
    (fun e ctx => Preserving (expression e ctx))
    (fun e ctx => Preserving (expressionCore e ctx))
    (fun keyword value arms expected => Preserving (matchExpr keyword value arms expected))
    (fun e => Preserving (place e))
    (fun env e => Preserving (plainPlace env e))
    (fun t a b => Preserving (binaryExpr t a b))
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
      | with_reducible apply generate_keeps
      | with_reducible apply indexValue_keeps
      | with_reducible apply windowBound_keeps
      | with_reducible apply branches_keep
      | retain_step
  all_goals first
    | exact arm_keeps _ _ (by assumption)
    | solve_by_elim only [*]

@[infer_steps] theorem expression_keeps (e ctx) : Preserving (expression e ctx) :=
  readers.1 e ctx

@[infer_steps] theorem place_keeps (e) : Preserving (place e) := readers.2.2.2.1 e

@[infer_steps] theorem hostCapture_keeps (e) : Preserving (hostCapture e) := by
  unfold hostCapture
  retains_types

end ViveProofs.Inference.Persistence
