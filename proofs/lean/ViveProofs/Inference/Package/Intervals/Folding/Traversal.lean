-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Tree
import ViveProofs.Inference.Package.Intervals.Folding.Literals
import ViveProofs.Inference.Package.Intervals.Folding.Arrays

/-! The production constant reader computes the expression value
    and represents exactly the candidate domains admitted by the
    typed tree, including all statements and match arms. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

private theorem types (c : Constants) : (view c).types = c.types := rfl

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
    | (with_reducible apply Computes.observe; intro c eq; subst eq; simp only [typeAt,target,types])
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
  all_goals compose
  all_goals try solve_by_elim only [*]
  all_goals try apply finish
  all_goals simp_all only [Prod.mk.injEq,Option.some.injEq,types]
  all_goals first | apply load | exact Computes.lift _

theorem compute_term (g : View) (e : Expr) : Computes g (Constants.foldExpr e) (term g e) := (readers g).1 e

/-- Once the receiver denotes a domain, both selectors run the literal
    checks at the use site, including the destination's carrier and range. -/
theorem compute_bound (g : View) (owner : Expr) (key : Token)
    (known : g.typeAt owner.site.key = some ty) (interval : g.types.domain ty = some d)
    (end_ : (key.text = "min" ∧ n = d.lower) ∨ (key.text = "max" ∧ n = d.upper)) :
    Computes g (Constants.foldExpr (.field owner key)) (literal g (.field owner key) n) := by
  have hit : g.types.bound? (g.typeAt owner.site.key) key.text = some n := by
    rcases end_ with ⟨name,rfl⟩ | ⟨name,rfl⟩ <;>
      simp [TypeEnv.bound?,NumericMember.named?,NumericMember.bound?,known,interval,name]
  have exact_ := compute_term g (.field owner key)
  rw [term.eq_def] at exact_
  simpa [hit] using exact_

theorem compute_body (g : View) (xs : Array Stmt) : Computes g (Constants.foldBlock xs) (body g xs) := (readers g).2 xs

end ViveProofs.Inference.Package.Intervals.Folding
