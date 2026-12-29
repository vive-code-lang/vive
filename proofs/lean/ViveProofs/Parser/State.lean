-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import ViveProofs.Parser.Movement
import ViveProofs.Parser.Region

namespace ViveProofs.Parser
open Vive.Surface Lean.Order
open scoped Pass.Recursion

abbrev ReadExpr : ExprRule := fun m => Reads (expression m)

private theorem all_admissible {α β : Type} [CCPO β] {P : β → Prop} (h : admissible P) :
    admissible (fun f : α → β => ∀ a, P (f a)) :=
  admissible_pi_apply (fun _ => P) (fun _ => h)

private theorem advances_admissible (α : Type) : admissible (Advances (α := α)) :=
  sound_admissible _

theorem advances_operandLabel : Advances Vive.Surface.Parser.operandLabel := by
  unfold Vive.Surface.Parser.operandLabel dottedFields Vive.Surface.Parser.fieldLabel
  cursor_motion

theorem advances_selected (base field read) (ok : Advances read) :
    Advances (Vive.Surface.Parser.selectMember base field read) := by
  unfold Vive.Surface.Parser.selectMember
  cursor_motion acceptKeyword, advances_application, advances_arguments

theorem advances_spelling (r : SyntaxResult α) : Advances (typeSpelling r) := by
  cases r with
  | ok x => exact Advances.pure x
  | error e => exact Advances.syntaxError e.token e.message

scoped macro "parser_motion" "[" extra:term,* "]" : tactic =>
  `(tactic| cursor_motion acceptKeyword, Option.forall, and_self, advances_spelling, advances_number, advances_application,
    advances_operandLabel, advances_arguments, advances_brackets, advances_selected, $[$extra:term],*)

/-- Each parser in the recursive group works inside the same input snapshot. -/
structure Forward : Prop where
  expression : ∀ p, Advances (Vive.Surface.expression p)
  operators : ∀ p e seen, Advances (Vive.Surface.Parser.operators p e seen)
  membership : ∀ t e, Advances (Vive.Surface.Parser.membership t e)
  postfixes : ∀ e, Advances (Vive.Surface.Parser.postfix e)
  argument : Advances Vive.Surface.Parser.argument
  primary : ∀ t spelling, Advances (Vive.Surface.Parser.primary t spelling)

theorem forward : Forward := by
  refine' match expression.fixpoint_induct
    (fun f => ∀ p, Advances (f p))
    (fun f => ∀ p e seen, Advances (f p e seen))
    (fun f => ∀ t e, Advances (f t e))
    (fun f => ∀ e, Advances (f e))
    Advances
    (fun f => ∀ t spelling, Advances (f t spelling))
    (all_admissible (advances_admissible _))
    (all_admissible (all_admissible (all_admissible (advances_admissible _))))
    (all_admissible (all_admissible (advances_admissible _)))
    (all_admissible (advances_admissible _))
    (advances_admissible _)
    (all_admissible (all_admissible (advances_admissible _)))
    .. with
    | ⟨expr, op, member, post, arg, atom⟩ => ⟨expr, op, member, post, arg, atom⟩
  all_goals intros
  all_goals try parser_motion [seqLeft_eq_bind, Vive.Surface.Parser.subscript, Vive.Surface.Parser.windowPrefix?,
    Vive.Surface.Parser.projectedArgument, Vive.Surface.Parser.rangeSource, Vive.Surface.Parser.fieldLabel, checkMemberStart]
  all_goals intros; split <;> parser_motion []

end ViveProofs.Parser
