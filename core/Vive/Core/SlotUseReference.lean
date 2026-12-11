-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands.Laws
import Vive.Core.SlotUse
import Vive.Core.WrittenSlots
import Vive.Core.Reference.Primitive.Eval

namespace Vive.Core.SlotUse
open Reference

/-- Even without a write summary, an ordinary primitive cannot replace a scalar
    register outside its explicit operands. Calls use their separate transfer rule. -/
theorem unlisted_frame (unknown : Range.writtenSlots true op = none) (apart : disjoint i op = true)
    (raw : runOp policy s mem op = .ok out) : out.slots[i]? = s[i]? := by
  suffices stable : Result.Ensures (fun out : Reference.Effect => out.slots[i]? = s[i]?) (runOp policy s mem op) by
    unfold Result.Ensures at stable
    exact stable out raw
  cases op <;> try contradiction
  all_goals
    dsimp only [disjoint] at apart
    simp [Operation.foldOperands,Operation.traverse] at apart
    dsimp only [runOp]
    repeat' first
      | apply Result.ensures_bind.mpr; intro _ _
      | exact Result.ensures_throw _
      | apply (Result.ensures_pure _).mpr
      | split
  all_goals simp [Array.set!_eq_setIfInBounds,apart]

end Vive.Core.SlotUse
