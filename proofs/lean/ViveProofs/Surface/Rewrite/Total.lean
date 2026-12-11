-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Tree

/-! A rewrite whose token actions always succeed has
    a result for every finite tree. In particular this applies to
    numeric template substitution before ordinary type checking. -/

namespace ViveProofs.Surface.Rewrite

open Vive.Surface

structure Total (r : NameRewrite) : Prop where
  call : ∀ t, Possible (r.call t)
  annotation : ∀ t, Possible (r.annotation t)
  selector : ∀ x t, Possible (r.selector x t)

private theorem Total.optional (h : Total r) (t : Option Token) : Possible (t.mapM r.annotation) := by
  cases t with
  | none => exact possible_pure _
  | some n => exact possible_bind (h.annotation n) (fun _ => possible_pure _)

private theorem total (h : Total r) :
    (∀ x, Possible (r.expr x)) ∧ (∀ st, Possible (r.stmt st)) ∧
    (∀ arm, Possible (r.statementArm arm)) ∧ (∀ arm, Possible (r.valueArm arm)) := by
  apply NameRewrite.expr.mutual_induct (fun e => Possible (r.expr e)) (fun st => Possible (r.stmt st))
    (fun a => Possible (r.statementArm a)) (fun a => Possible (r.valueArm a))
  all_goals intros
  all_goals first
    | unfold NameRewrite.expr
    | unfold NameRewrite.stmt
    | unfold NameRewrite.statementArm
    | unfold NameRewrite.valueArm
  all_goals repeat' first
    | assumption
    | exact possible_pure _
    | exact h.call _
    | exact h.selector _ _
    | exact h.optional _
    | exact possible_mapM (by assumption)
    | refine possible_bind ?_ (fun _ => ?_)

theorem Total.expr (h : Total r) (e : Expr) : Possible (r.expr e) := (total h).1 e
theorem Total.stmt (h : Total r) (s : Stmt) : Possible (r.stmt s) := (total h).2.1 s
theorem Total.block (h : Total r) (b : Array Stmt) : Possible (b.mapM r.stmt) := possible_mapM (fun x _ => h.stmt x)

end ViveProofs.Surface.Rewrite
