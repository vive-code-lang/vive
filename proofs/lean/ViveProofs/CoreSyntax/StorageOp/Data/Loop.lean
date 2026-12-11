-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope
import ViveProofs.Except.Checks

/-! A record transfer checks each assigned position against
    the corresponding field in the concrete declaration. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope expectTy)

theorem check_iff (s : OperandScope) (xs : List (Nat × Field)) (ids : List Nat) :
    (do
      for (i,f) in xs do expectTy (s.slot i) f.ty
      return ids) = .ok out ↔ (∀ p ∈ xs, (s.slot p.1).ty = p.2.ty) ∧ ids = out := by
  rw [eq_comm (a := ids)]
  apply except_forIn_result
  rintro ⟨i,f⟩ move
  cases e : expectTy (s.slot i) f.ty <;>
    simp [e,bind,Except.bind,pure,Except.pure,←SystemOp.expected]
  exact eq_comm

end ViveProofs.CoreSyntax.StorageOp.Data
