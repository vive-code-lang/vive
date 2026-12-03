-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Basic
import Vive.Core.Check.OperandTypes

/-! The source resolver matches token lists against opcode spellings
    and arities. Expose the decision tree and prove its postcondition
    branch by branch, without a second table of spellings. -/
namespace Vive.Core.Check.OperandScope

open Result

private theorem choice {p : Prop} [Decidable p] {f : p → Result α} {g : ¬p → Result α}
    (a : ∀ h, Ensures Q (f h)) (b : ∀ h, Ensures Q (g h)) : Ensures Q (dite p f g) := by
  split <;> first | apply a | apply b

private theorem sequence {xs : List String} {nil : Result β} {cons : String → List String → Result β → Result β}
    (a : Ensures Q nil) (b : ∀ x xs h, Ensures Q (cons x xs h)) :
    Ensures Q (@List.rec _ (fun _ => Result β) nil cons xs) := by
  cases xs <;> first | exact a | apply b

open Lean Elab Tactic in
/-- Expose the token-list match under a result postcondition. -/
elab "tokenCases" : tactic => do
  evalTactic (← `(tactic| try dsimp only []))
  let action := (← getMainTarget).appArg!
  let .const matcher _ := action.getAppFn | throwError "expected a token-list match"
  evalTactic (← `(tactic| delta $(mkIdent matcher)))
  evalTactic (← `(tactic|
    repeat' first
      | apply sequence
      | apply choice
      | (intro arg; try subst arg)
      | exact ensures_throw _))

macro "opcodeCases " decl:ident : tactic => `(tactic| (unfold $decl; tokenCases))

end Vive.Core.Check.OperandScope
