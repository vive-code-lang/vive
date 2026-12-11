-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Check.Flow.Edits

/-! Single-operation writes for fixed-arity frame effects. -/

namespace Vive.Core.Check.Flow.Edits

open Result

def repeated : Op → Bool
  | .bank .cleanup | .endLoans .. | .inject .. | .caseOf .. | .pack .. | .unpack .. | .call .. => true
  | _ => false

local macro "moved" : tactic => `(tactic|
  repeat' first
    | exact identical
    | exact failed
    | apply out
    | apply with_result; intro _ _
    | exact Edited.refl
    | apply Edited.mark
    | apply Edited.put
    | exact borrowed_ordinary (by assumption)
    | rfl
    | split
    | solve | simp only [touches_scalar,touches_table,touches_fromWords,touches_window,beq_self_eq_true]
    | simp [touches,refreshAll,Operation.foldOperands,Operation.traverse,changed])

set_option maxHeartbeats 0 in
theorem simple (free : repeated op = false) :
    Ensures (Both c op s) (transfer c pc held s op) := by
  cases op
  case' bank a | host a | protocol a | destination a | object a => cases a
  all_goals try contradiction
  all_goals dsimp only [transfer]
  all_goals try apply unchanged
  all_goals moved

end Vive.Core.Check.Flow.Edits

