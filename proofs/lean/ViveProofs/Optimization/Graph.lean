-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Lowering
import ViveProofs.Surface.Frontend

/-! Compose the selected source graph's translation with the optimizer
validator. Observations keep the argument positions, ordinary return bit,
fault, memory and provider state. Locals are private to an activation. -/

namespace ViveProofs.Optimization
open Vive.Core Vive.Compiler.Optimization

theorem source_outcomes {s : Surface.Selected input src catalog root}
    (optimized : Certificate s.graph target root mode) (req : optimized.requires args oracle) :
    Outcome s.whole.meaning root policy oracle args m host result final state ↔
      Outcome target root policy oracle args m host result final state := by
  let expansion : Exact s.graph s.whole.meaning root := ⟨s.selection.local_,s.whole.backward,s.whole.forward⟩
  exact expansion.outcomes.symm.trans (optimized.outcomes req)

end ViveProofs.Optimization
