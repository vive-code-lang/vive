-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Tree
import ViveProofs.Inference.Package.Intervals.Folding.Literals
import ViveProofs.Inference.Package.Intervals.Folding.Arrays

/-! The production constant reader computes the expression value
    and represents exactly the candidate domains admitted by the
    typed tree, including all statements and match arms. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

local macro "compose" : tactic => `(tactic|
  repeat' first
    | assumption
    | with_reducible apply load
    | with_reducible apply finish
    | with_reducible apply Computes.pure
    | with_reducible apply Computes.lift
    | with_reducible apply Computes.ignored
    | with_reducible apply Computes.mapM
    | with_reducible apply Computes.array_for
    | with_reducible apply_assumption (config := {exfalso := false})
    | with_reducible apply Computes.then_
    | (with_reducible intro)
    | simp only
    | split)

private theorem readers (g : View) :
    (∀ e, Computes g (Constants.foldExpr e) (term g e)) ∧
    (∀ xs, Computes g (Constants.foldBlock xs) (body g xs)) := by
  apply Constants.foldExpr.mutual_induct
    (fun e => Computes g (Constants.foldExpr e) (term g e))
    (fun xs => Computes g (Constants.foldBlock xs) (body g xs))
  all_goals intros
  all_goals first | unfold Constants.foldExpr term | unfold Constants.foldBlock body
  all_goals try (with_reducible apply Computes.observe; intro c eq; subst g; simp only [typeAt,target])
  all_goals compose
  all_goals try solve_by_elim only [*]
  all_goals try apply finish
  simp_all only [Prod.mk.injEq,Option.some.injEq]
  exact Computes.lift _

theorem compute_term (g : View) (e : Expr) : Computes g (Constants.foldExpr e) (term g e) := (readers g).1 e

theorem compute_body (g : View) (xs : Array Stmt) : Computes g (Constants.foldBlock xs) (body g xs) := (readers g).2 xs

end ViveProofs.Inference.Package.Intervals.Folding
