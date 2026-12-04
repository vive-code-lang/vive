-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Predicates.Pair
import ViveProofs.Inference.Predicates.Host
import ViveProofs.Inference.Predicates.Logic

/-! In a context of ordinary types, equality takes the scalar
    comparison path. Its operands contribute both sets of
    constraints and the shared scalar obligation. -/
namespace ViveProofs.Inference.Predicates
open Vive.Surface Vive.Surface.Elaboration Unification

def comparator (t : Token) (a b : Expr) : Solve Var := do
  let x ← expression a
  let y ← expression b
  pair t x y

theorem compared {t : Token} (ok : equality t.text) (ready : Ready q) :
    ∃ z, expression (.binary t a b) none q = comparator t a b z ∧ Change q z [] ∧
      (∃ v, hostPath a q = .ok none v ∧ hostPath b v = .ok none z) ∧ ∀ σ, Model q.store σ → Model z.store σ := by
  obtain ⟨v,read,step,keep⟩ := nonhost ready a
  obtain ⟨z,read',step',keep'⟩ := nonhost step.ready b
  refine ⟨z,?_,step.then step',⟨v,read,read'⟩,fun σ m => keep' σ (keep σ m)⟩
  obtain ⟨skip,no⟩ := equal_plain ok
  unfold equality at ok
  unfold logical at skip
  rw [expression_none,expressionCore,binaryExpr.eq_def]
  simp only [ok,skip,no,Bool.false_eq_true,↓reduceIte,bind_pure,pure_bind]
  simp only [Bind.bind,EStateM.bind,pure,EStateM.pure,read,read']
  rfl

theorem equality_generates {t : Token} (ok : equality t.text) {basis : Basis γ}
    (lhs : Generates (expression a) l basis) (rhs : Generates (expression b) r basis) :
    Generates (expression (.binary t a b)) (l.binary r (equalRule t)) basis := by
  intro q ctx
  obtain ⟨z,eq,step,_,keep⟩ := compared (a := a) (b := b) ok (basis.ready ctx)
  rw [eq]
  have rule_ := lhs.binary rhs (paired t) z (basis.after ctx step)
  rw [basis.same step.same,step.same.path] at rule_
  exact rule_.enter step keep

theorem generates {t : Token} (ok : Operator t.text) {basis : Basis γ}
    (lhs : Generates (expression a) l basis) (rhs : Generates (expression b) r basis)
    (left : InContext a l basis) (right : InContext b r basis) :
    Generates (expression (.binary t a b)) (l.binary r (rule t)) basis := by
  rcases ok with h|h
  · rw [rule,if_pos h]
    exact logic_generates h left right
  · rw [rule,if_neg (by simp [(equal_plain h).1])]
    exact equality_generates h lhs rhs

end ViveProofs.Inference.Predicates
