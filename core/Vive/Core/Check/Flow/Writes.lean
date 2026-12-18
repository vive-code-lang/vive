-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Effects
import Vive.Core.Check.Flow.Edits

/-! Single-operation writes for fixed-arity frame effects. -/

namespace Vive.Core.Check.Flow.Edits

open Result

def repeated : Op → Bool
  | .bank .cleanup | .endLoans .. | .inject .. | .caseOf .. | .pack .. | .unpack .. | .call .. => true
  | _ => false

theorem simple (free : repeated op = false) :
    Ensures (Both c op s) (transfer c pc held s op) := by
  cases op
  case' fillRange _ first _ _ => cases first
  case' bank a | host a | protocol a | destination a | object a => cases a
  all_goals try contradiction
  all_goals dsimp only [transfer]
  all_goals try apply unchanged
  all_goals try slotEffects
  all_goals repeat' first
    | apply after_check
    | exact identical
    | exact failed
    | apply out
    | apply with_result; intro _ _
    | split
  all_goals repeat' first | exact Edited.refl | apply Edited.mark | apply Edited.put
  all_goals first
    | rfl
    | exact borrowed_ordinary (by assumption)
    | solve | simp only [touches_scalar,touches_table,touches_fromWords,touches_openScalar,touches_window,beq_self_eq_true]
    | simp [touches,refreshAll,Operation.foldOperands,Operation.traverse,changed]

end Vive.Core.Check.Flow.Edits
