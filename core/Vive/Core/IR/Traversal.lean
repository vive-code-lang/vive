-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Retract
import Vive.Core.IR.Operands.Fold

namespace Vive.Core.Operation

/-- Folding the mapped operation sees the transformed operands in order. -/
theorem foldOperands_map (op : Operation S A) (s : IR.Role → S → T) (w : A → B) (init : σ)
    (slot : σ → IR.Role → T → σ) (word : σ → B → σ) :
    (op.mapOperands s w).foldOperands init slot word =
      op.foldOperands init (fun st role i => slot st role (s role i)) (fun st x => word st (w x)) := by
  dsimp only [foldOperands]
  rw [traverse_map]
  apply traverse_rel (r := Eq) op _ _ init init rfl
  · intro _ _ _ _ eq; cases eq; rfl
  · intro _ _ _ eq; cases eq; rfl

end Vive.Core.Operation
