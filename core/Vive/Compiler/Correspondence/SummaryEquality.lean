-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.CallSummary

/-! Structural equality for the call facts used to optimize a linked worker. -/
namespace Vive.Core

private instance : LawfulBEq AccessPayload where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b
    all_goals
      first
      | contradiction
      | rename_i x y
        have eq : x = y := eq_of_beq h
        subst y
        rfl
  rfl := by
    intro a
    cases a <;> rename_i x <;> exact LawfulBEq.rfl (a := x)

private instance : LawfulBEq ByteLayout where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction
  rfl := by intro a; cases a <;> rfl

/-- Refine the derived Boolean conjunction to component equalities. -/
private theorem fields (α : Type) [BEq α]
    (ok : ∀ a b : α, (a == b) = true ↔ a = b := by
      intro a b
      change (_ && _) = true ↔ _
      cases a; cases b; simp [beq_iff_eq,and_assoc]) : LawfulBEq α where
  eq_of_beq := (ok _ _).mp
  rfl := (ok _ _).mpr rfl

private instance : LawfulBEq ExactAccess := fields ExactAccess
private instance : LawfulBEq ReturnBounds.Summary := fields ReturnBounds.Summary
private instance : LawfulBEq LoanSplit := fields LoanSplit
private instance : LawfulBEq EarlySuccess := fields EarlySuccess
private instance : LawfulBEq Footprint := fields Footprint
instance : LawfulBEq CallSummary := fields CallSummary

end Vive.Core
