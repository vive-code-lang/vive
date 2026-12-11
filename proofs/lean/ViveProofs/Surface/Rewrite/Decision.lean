-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Tree

/-! The terminating production name rewrite computes exactly the
    lexical tree relation for the supplied token rules. -/

namespace ViveProofs.Surface.Rewrite

open Vive.Surface

structure Implements (r : NameRewrite) (p : Policy) : Prop where
  call : ∀ t u, r.call t = .ok u ↔ p.call t u
  annotation : ∀ t u, r.annotation t = .ok u ↔ p.annotation t u
  selector : ∀ x t role, r.selector x t = .ok role ↔ p.selector x t role

theorem optional_iff (h : Implements r p) (x y : Option Token) :
    x.mapM r.annotation = .ok y ↔ Optional p.annotation x y := by
  cases x <;> cases y <;> simp only [Option.mapM, bind_ok, pure_ok, h.annotation, Optional] <;> simp

private theorem children (rule : α → β → Prop) {f : α → Except String β} {xs : Array α}
    (h : ∀ x ∈ xs, Specifies f rule x) (ys : Array β) :
    xs.mapM f = .ok ys ↔ Paired rule xs ys := mapM_spec h ys

private theorem tree (h : Implements r p) :
    (∀ x, Specifies r.expr (Expression p) x) ∧ (∀ st, Specifies r.stmt (Statement p) st) ∧
    (∀ arm, Specifies r.statementArm (CaseArm p) arm) ∧ (∀ arm, Specifies r.valueArm (ValueArm p) arm) := by
  apply NameRewrite.expr.mutual_induct (Specifies r.expr (Expression p)) (Specifies r.stmt (Statement p))
    (Specifies r.statementArm (CaseArm p)) (Specifies r.valueArm (ValueArm p))
  all_goals intros
  all_goals intro out
  all_goals first
    | unfold NameRewrite.expr
    | unfold NameRewrite.stmt
    | unfold NameRewrite.statementArm
    | unfold NameRewrite.valueArm
  all_goals simp (disch := assumption) only [bind_ok, pure_ok, h.call, h.selector, optional_iff h,
    children (Expression p), children (Statement p), children (CaseArm p), children (ValueArm p), Paired, and_assoc]
  all_goals try unfold Specifies at *
  all_goals try simp only [*]
  all_goals
    constructor
    · intro read
      repeat' first
        | (subst out; constructor <;> assumption)
        | obtain ⟨_, read⟩ := read
    · intro deriv
      cases deriv
      repeat' first
        | assumption
        | rfl
        | (apply And.intro; rotate_left)
        | apply Exists.intro
        | exact ()

theorem expression_iff (h : Implements r p) (x y) : r.expr x = .ok y ↔ Expression p x y := (tree h).1 x y
theorem statement_iff (h : Implements r p) (x y) : r.stmt x = .ok y ↔ Statement p x y := (tree h).2.1 x y

theorem block_iff (h : Implements r p) (xs ys : Array Stmt) :
    xs.mapM r.stmt = .ok ys ↔ Block p xs ys := mapM_spec (fun x _ => (tree h).2.1 x) ys

/-- Use the exact callback decisions, for properties of the tree
    that hold under every successful choice of names. -/
def observed (r : NameRewrite) : Policy where
  call := fun t u => r.call t = .ok u
  annotation := fun t u => r.annotation t = .ok u
  selector := fun x t role => r.selector x t = .ok role

theorem observing (r : NameRewrite) : Implements r (observed r) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem block (ok : xs.mapM r.stmt = .ok ys) : Block (observed r) xs ys :=
  (block_iff (observing r) xs ys).mp ok

end ViveProofs.Surface.Rewrite
