-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Deferred
import Vive.Core.Check.OperandTypes.Objects
import Vive.Core.Check.Resolve.Generated
import Vive.Core.Result.Lists

/-! Loan endings supply slot bounds. The flow step checks their
    loan types. All other generated commands are typed immediately. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem Matched.ending (m : Matched d g) {names : List String} :
    Ensures (Resolved g) (do return .endLoans (← names.mapM d.index)) := by
  apply ensures_bind.mpr
  intro ids hit
  apply (ensures_pure _).mpr
  apply Or.inr
  intro i hi
  obtain ⟨_,_,h⟩ := mapM_produced hit hi
  exact m.bound h

theorem Matched.generated (m : Matched d g) (lookup : SameLookup records g.records) :
    Ensures (Resolved g) (resolveGeneratedOp records d words) := by
  opcodeCases resolveGeneratedOp
  case fallback => exact ensures_throw _
  case end_loans => exact m.ending
  all_goals operandsOf m
  all_goals apply Or.inl
  all_goals directOperands
  all_goals rw [← ObjectShape.elementLoan_lookup lookup]; assumption

end Vive.Core.Check.OperandScope
