-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Lift a reader's exact admissibility relation through an optional value. -/
namespace ViveProofs.CoreSyntax.Types

theorem option_iff (read : α → Except ε β) (rule : α → β → Prop) (ok : ∀ a b, read a = .ok b ↔ rule a b) :
    Option.mapM read x = .ok y ↔ Option.Rel rule x y := by
  constructor
  · intro hit
    cases x with
    | none => cases hit; exact .none
    | some a =>
      cases e : read a <;> simp [Option.mapM,e,bind,Except.bind,pure,Except.pure] at hit
      cases hit
      exact .some ((ok _ _).mp e)
  · intro h
    cases h with
    | none => rfl
    | some h => simp [Option.mapM,(ok _ _).mpr h,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Types
