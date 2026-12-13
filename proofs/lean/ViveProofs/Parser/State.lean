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

theorem advances_operandLabel : Advances Vive.Surface.Parser.operandLabel := by
  unfold Vive.Surface.Parser.operandLabel dottedFields Vive.Surface.Parser.fieldLabel
  cursor_motion

theorem advances_located (head st) : Advances (Vive.Surface.Parser.locatedStatement head st) := by
  unfold Vive.Surface.Parser.locatedStatement
  cursor_motion advances_heads

theorem advances_returned (head read) (ok : Advances read) : Advances (Vive.Surface.Parser.returned head read) := by
  unfold Vive.Surface.Parser.returned
  cursor_motion advances_arms, advances_located

theorem advances_selected (base field logical read) (ok : Advances read) :
    Advances (Vive.Surface.Parser.selectMember base field logical read) := by
  unfold Vive.Surface.Parser.selectMember
  cursor_motion advances_application, advances_recordCall, advances_arguments

scoped macro "parser_motion" "[" extra:term,* "]" : tactic =>
  `(tactic| cursor_motion Option.forall, and_self, advances_typeRef, advances_number, advances_payloads, advances_close,
    advances_application, advances_heads, advances_recordCall, advances_setMember, advances_operandLabel, advances_arguments,
    advances_brackets, advances_braces, advances_arms, advances_located, advances_returned, advances_selected, $[$extra:term],*)

/-- Each parser in the recursive group works inside the same input snapshot. -/
structure Forward : Prop where
  expression : ∀ p, Advances (Vive.Surface.expression p)
  operators : ∀ l p e seen, Advances (Vive.Surface.Parser.operators l p e seen)
  membership : ∀ t e, Advances (Vive.Surface.Parser.membership t e)
  postfixes : ∀ l e, Advances (Vive.Surface.Parser.postfix l e)
  primary : ∀ t l spelling, Advances (Vive.Surface.Parser.primary t l spelling)
  argument : ∀ l, Advances (Vive.Surface.Parser.argument l)
  block : Advances Vive.Surface.block
  branchBody : Advances Vive.Surface.branchBody
  statement : Advances Vive.Surface.statement
  statementFrom : ∀ t, Advances (Vive.Surface.statementFrom t)

theorem forward : Forward := by
  refine' match expression.fixpoint_induct
    (fun f => ∀ p, Advances (f p))
    (fun f => ∀ l p e seen, Advances (f l p e seen))
    (fun f => ∀ t e, Advances (f t e))
    (fun f => ∀ l e, Advances (f l e))
    (fun f => ∀ l, Advances (f l))
    (fun f => ∀ t l spelling, Advances (f t l spelling))
    Advances Advances (fun f => ∀ t, Advances (f t)) Advances
    (all_admissible (advances_admissible _))
    (all_admissible (all_admissible (all_admissible (all_admissible (advances_admissible _)))))
    (all_admissible (all_admissible (advances_admissible _)))
    (all_admissible (all_admissible (advances_admissible _)))
    (all_admissible (advances_admissible _))
    (all_admissible (all_admissible (all_admissible (advances_admissible _))))
    (advances_admissible _) (advances_admissible _) (all_admissible (advances_admissible _)) (advances_admissible _)
    .. with
    | ⟨expr, op, member, post, arg, atom, block, stmt, from_, branch⟩ =>
      ⟨expr, op, member, post, atom, arg, block, branch, stmt, from_⟩
  all_goals intros
  all_goals try parser_motion [Vive.Surface.Parser.replacement, Vive.Surface.Parser.assignmentOp,
    seqLeft_eq_bind, Vive.Surface.Parser.subscript, Vive.Surface.Parser.windowPrefix?, Vive.Surface.Parser.actualValue, Vive.Surface.Parser.projectedArgument,
    Vive.Surface.Parser.rangeSource, Vive.Surface.Parser.fieldLabel]
  -- Bind the leading token before splitting a branch reader.
  all_goals try (apply Advances.bind _ _ Advances.peek; intro t)
  all_goals intros; split <;> parser_motion []

end ViveProofs.Parser
