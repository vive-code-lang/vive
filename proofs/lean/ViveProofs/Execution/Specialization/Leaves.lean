-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.Resolve.Opcode
import Vive.Core.KeyLower.SourceGraph

/-! Storage, scalar and constructor syntax issues ordinary operations. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Check.OperandScope (through)

def LocalOp (op : Op) := KeyLower.keyOperand? (.step op 0 0) = none

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

macro "ordinaryResult" : tactic => `(tactic| (
  try simp only [bind_assoc,pure_bind]
  repeat' readStep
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

theorem integer : Ensures LocalOp (resolveInteger d fn dst ws) := by
  unfold resolveInteger
  ordinaryResult

theorem lane : Ensures LocalOp (resolveLane d dst op ws) := by
  unfold resolveLane
  ordinaryResult

private theorem pair : Ensures (fun _ => True) (OperandScope.float d name) := by unfold Ensures; intros; trivial

theorem float : Ensures LocalOp (resolveScalar d name dst ws) := by
  unfold resolveScalar
  split
  case' isTrue =>
    split <;> try exact ensures_throw _
    apply through pair
    rintro ⟨i,p⟩ _
  case' isFalse =>
    apply through pair
    rintro ⟨i,p⟩ _
    tokenCases
  all_goals
    try dsimp only []
    repeat' readStep (OperandScope.float => apply through pair; rintro ⟨_,_⟩ _)
  all_goals rfl

end ViveProofs.Execution.Specialization
