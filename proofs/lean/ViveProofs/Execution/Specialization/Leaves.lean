-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Floating
import Vive.Core.Check.Resolve.Opcode
import Vive.Core.KeyLower.SourceGraph

/-! Storage, scalar and constructor syntax issues ordinary operations. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Check.OperandScope (through)

def LocalOp (op : Op) := KeyLower.keyOperand? (.step op 0 0) = none

macro "ordinaryResult" : tactic => `(tactic| (
  readSteps
  all_goals repeat' first | rfl | split
))

theorem sparse : Ensures LocalOp (resolveSparseOp records d ws) := by
  opcodeCases resolveSparseOp
  case fallback => exact ensures_throw _
  all_goals ordinaryResult

theorem buffer : Ensures LocalOp (resolveBufferOp d ws) := by
  opcodeCases resolveBufferOp
  case fallback => exact ensures_throw _
  all_goals ordinaryResult

theorem storage : Ensures LocalOp (resolveStorageOp records d ws) := by
  unfold resolveStorageOp
  split
  · simpa only [bind_pure] using sparse
  apply through buffer
  intro op ok
  split <;> simp only [ensures_bind,ensures_pure] <;> intros <;> exact ok

theorem word : Ensures LocalOp (resolveWordOp d ws) := by
  opcodeCases resolveWordOp
  all_goals repeat' first | exact ensures_throw _ | split
  all_goals ordinaryResult

theorem variant : Ensures LocalOp (resolveVariant p d open_ name arm fields) := by
  unfold resolveVariant
  ordinaryResult

theorem product : Ensures LocalOp (resolveProduct p d open_ name fields) := by
  unfold resolveProduct
  ordinaryResult

theorem integer : Ensures LocalOp (typedInteger d fn dst ws) := by
  unfold typedInteger resolveInteger
  ordinaryResult

theorem lane : Ensures LocalOp (resolveLane d dst op ws) := by
  unfold resolveLane
  ordinaryResult

private theorem pair : Ensures (fun _ => True) (OperandScope.float d name) := by unfold Ensures; intros; trivial

private theorem concreteFloat : Ensures LocalOp (resolveScalar d name dst ws) := by
  scalarCases (apply through pair; rintro ⟨i,p⟩ _)
  all_goals readSteps (OperandScope.float => apply through pair; rintro ⟨_,_⟩ _)
  all_goals rfl

theorem float : Ensures LocalOp (typedFloating d name dst ws) := by
  have ordinary := concreteFloat (d:=d) (name:=name) (dst:=dst) (ws:=ws)
  unfold Ensures at ordinary ⊢
  intro op ok
  rcases OperandScope.typedFloating_cases ok with closed | ⟨_,_,_,_,_,_,rfl⟩
  · exact ordinary _ closed
  · rfl

end ViveProofs.Execution.Specialization
