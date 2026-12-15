-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Bodies

/-! Descriptor forwarding follows the positions of matching actuals.
    Each ordinary instruction must preserve the descriptor slot. -/
namespace ViveProofs.Inputs.Descriptor
open Vive.Core

private theorem slot (s : Slot) : ByteInputs.input s ↔
    s.live ∧ s.origins = none ∧ (s.ty.isByteView ∨ ∃ t, s.ty = .slice t) := by
  unfold ByteInputs.input
  cases s.ty <;> simp [Ty.isLoanDescriptor, and_assoc]

private theorem eligible (q : CheckedProc) (i : Nat) (s : Slot) :
    ByteInputs.inputAt q s i ↔ Kind.descriptor.eligible q i s := by
  unfold ByteInputs.inputAt Kind.eligible
  simp only [Bool.and_eq_true,slot,and_assoc]
  cases q.decl.nativeLeaf <;> simp
  rename_i leaf
  cases leaf <;> simp
  case region op => cases op <;> simp

private theorem aligned (ins : Instr) :
    ByteInputs.Allows xs i ins ↔ Kind.descriptor.permits d xs i ins := by
  unfold ByteInputs.Allows
  split
  · simp [Kind.permits]
  · rw [Kind.permits.eq_2] <;> first | assumption | simp
  · rw [Kind.permits.eq_4] <;> first | assumption | simp

theorem offers (q : CheckedProc) : Offers (ByteInputs.rules q) p i ↔ Kind.descriptor.accepts q p i := by
  unfold Offers Contains Kind.accepts Kind.initial
  rw [ByteInputs.conditions]
  simp only [eligible,aligned (d := q.decl)]

end ViveProofs.Inputs.Descriptor
