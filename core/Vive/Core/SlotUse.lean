-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.SlotUse

def argUses (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

/-- Scheduler and bank operations have implicit frame effects. Ordinary operations
    use the shared operand fold. Variable-length operands use short-circuit membership. -/
def disjoint (slot : Nat) : Op → Bool
  | .bank _ | .protocol _ | .choice | .joinStart => false
  | .pack i fields | .unpack i fields => i != slot && !fields.contains slot
  | .fromWords i words => i != slot && !words.any (argUses slot)
  | .call _ _ actuals windows => !actuals.contains slot &&
      !windows.any (fun w => argUses slot w.start || argUses slot w.count)
  | op => op.foldOperands true (fun apart _ i => apart && i != slot)
      (fun apart a => apart && !argUses slot a)

end Vive.Core.SlotUse
