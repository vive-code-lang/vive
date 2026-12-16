-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Place
import ViveProofs.CoreSyntax.StorageOp.Prepared.Fields

/-! Place operands select a declared field or receive a private
    borrowed or copied slot before their instruction. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check

theorem actual (env : FieldsNamed rs) (start : Frame b) (ok : PlaceOperands.actual rs d line b n formal byValue = .ok (out,k)) :
    Frame out := by
  cases PlaceOperands.actual_cases ok with
  | same | reuse => exact start
  | place hit => exact path env start hit
  | project => apply Inventory.push start; right; reserved_word "field"
  | borrow => apply Inventory.push start; right; reserved_word "borrow"

theorem operation (env : FieldsNamed rs) (start : Frame b) (ok : PlaceOperands.operation rs d line b = .ok (out,k)) :
    Frame out := by
  obtain ⟨_,_,placed,opened⟩ := PlaceOperands.operation_cases ok
  have prior := (PlaceOperands.resolvePlaces_cases placed).preserves Frame start
    (fun h => path env start h) (fun prev h => actual env prev h)
  cases opened
  · exact prior
  · apply Inventory.push prior; right; reserved_word "element"
  · simp only [PlaceOperands.Builder.fieldRef]
    split
    · exact prior
    · apply Inventory.push prior; right; reserved_word "field"

end ViveProofs.CoreSyntax.StorageOp.Prepared
