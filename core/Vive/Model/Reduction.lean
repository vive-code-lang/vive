-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic.Basic

namespace Vive.Model

open Lean Elab Tactic Meta

/-- Prove an equality by kernel reduction, even with free inputs.
The elaborator constructs `Eq.refl rhs`. The kernel checks that the
left side reduces to the same value and rejects the theorem otherwise. -/
scoped elab "kernel_rfl" : tactic => withMainContext do
  let some (_, _, rhs) := (← getMainTarget).eq? | throwError "expected an equality"
  closeMainGoal `kernel_rfl (← mkEqRefl rhs)

end Vive.Model
