-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import ViveProofs.Parser.Movement
import ViveProofs.Parser.Region

namespace ViveProofs.Parser
open Vive.Surface Lean.Order
open scoped Pass.Recursion

abbrev ReadExpr : ExprRule := fun m => Reads (expression m)

private theorem advances_literal? (t : Token) : Advances (openedLiteral? t) := by
  unfold openedLiteral?
  apply Advances.bind _ _ Advances.get
  intro _
  split <;> cursor_motion advances_useMember

theorem advances_setMember (t : Token) : Advances (Vive.Surface.Parser.setMember t) := by
  unfold Vive.Surface.Parser.setMember
  cursor_motion advances_literal?, advances_number, Option.forall, and_self

private theorem all_admissible {α β : Type} [CCPO β] {P : β → Prop} (h : admissible P) :
    admissible (fun f : α → β => ∀ a, P (f a)) :=
  admissible_pi_apply (fun _ => P) (fun _ => h)

private theorem advances_admissible (α : Type) : admissible (Advances (α := α)) :=
  sound_admissible _

theorem advances_heads (key : Nat × Nat) (tok : Token) :
    Advances (modify fun c => {c with statementHeads := c.statementHeads.insert key tok}) :=
  Advances.modify _ fun _ => ⟨rfl, Nat.le_refl _⟩

private theorem calls (xs : List String) :
    Advances (modify fun c => {c with collectedCalls := some xs}) :=
  Advances.modify _ fun _ => ⟨rfl, Nat.le_refl _⟩

theorem advances_recordCall (name : Token) : Advances (Vive.Surface.Parser.recordCall name) := by
  unfold Vive.Surface.Parser.recordCall
  apply Advances.bind _ _ Advances.get
  intro s
  split
  · exact calls _
  · exact Advances.pure _

local macro "motions" : tactic =>
  `(tactic| cursor_motion Option.forall, and_self, advances_typeRef, advances_number, advances_payloads, advances_close,
    advances_application, advances_heads, advances_recordCall, advances_setMember)

/-- Each parser in the recursive group works inside the same input snapshot. -/
structure Forward : Prop where
  expression : ∀ p, Advances (Vive.Surface.expression p)
  operators : ∀ l p e seen, Advances (Vive.Surface.Parser.operators l p e seen)
  membership : ∀ t e, Advances (Vive.Surface.Parser.membership t e)
  postfixes : ∀ l e, Advances (Vive.Surface.Parser.postfix l e)
  primary : ∀ t l spelling, Advances (Vive.Surface.Parser.primary t l spelling)
  argument : ∀ l, Advances (Vive.Surface.Parser.argument l)
  block : Advances Vive.Surface.block
  statement : Advances Vive.Surface.statement
  statementFrom : ∀ t, Advances (Vive.Surface.statementFrom t)

theorem forward : Forward := by
  refine match expression.fixpoint_induct
    (fun f => ∀ p, Advances (f p))
    (fun f => ∀ l p e seen, Advances (f l p e seen))
    (fun f => ∀ t e, Advances (f t e))
    (fun f => ∀ l e, Advances (f l e))
    (fun f => ∀ l, Advances (f l))
    (fun f => ∀ t l spelling, Advances (f t l spelling))
    Advances Advances (fun f => ∀ t, Advances (f t))
    (all_admissible (advances_admissible _))
    (all_admissible (all_admissible (all_admissible (all_admissible (advances_admissible _)))))
    (all_admissible (all_admissible (advances_admissible _)))
    (all_admissible (all_admissible (advances_admissible _)))
    (all_admissible (advances_admissible _))
    (all_admissible (all_admissible (all_admissible (advances_admissible _))))
    (advances_admissible _) (advances_admissible _) (all_admissible (advances_admissible _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ with
    | ⟨expr, op, member, post, arg, atom, block, stmt, from_⟩ =>
      ⟨expr, op, member, post, atom, arg, block, stmt, from_⟩
  all_goals intros
  all_goals try simp only [Vive.Surface.Parser.returned, Vive.Surface.Parser.locatedStatement,
    Vive.Surface.Parser.assignmentOp, Vive.Surface.Parser.arguments, Vive.Surface.Parser.commaList, Vive.Surface.Parser.selectMember,
    Vive.Surface.Parser.matchArms, Vive.Surface.Parser.braces, Vive.Surface.Parser.windowPrefix?, Vive.Surface.Parser.projectedArgument, Vive.Surface.Parser.rangeSource, Vive.Surface.Parser.fieldLabel]
  all_goals try simp only [Vive.Surface.Parser.brackets]
  all_goals try motions
  all_goals intros; split <;> motions

end ViveProofs.Parser
