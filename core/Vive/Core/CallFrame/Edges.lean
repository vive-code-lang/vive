-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Core.CallFrame

/-- The provider supplies opaque protocol signals. For ordinary
    operations only a possible refusal contributes a path. -/
def canRefuse : Op → Bool
  | .protocol _ => true
  | op => op.canTakeFailure

/-- Feasible local edges for the reference machine. Keep success and
refusal separate even if both return to the same instruction. -/
@[inline] abbrev outcomes (ins : Option Instr) (facts : α) (next : Op → Bool → α) : List (Nat × α) :=
  match ins with
  | some (.jump dst) => [(dst,facts)]
  | some (.step op yes no) =>
    (yes,next op true) :: (if canRefuse op then [(no,next op false)] else [])
  | _ => []

theorem outcome {ins : Option Instr} {facts : α} {next : Op → Bool → α}
    (here : ins = some (.step op yes no)) (possible : ok = true ∨ canRefuse op) :
    ((if ok then yes else no), next op ok) ∈ outcomes ins facts next := by
  cases ok <;> simp_all [outcomes]

end Vive.Core.CallFrame
