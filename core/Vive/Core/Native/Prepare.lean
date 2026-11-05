-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Workers
import Vive.Core.Optimize.Inputs
import Vive.Core.CLayout

namespace Vive.Core.Native

def Lowering.prepare (graph : Checked) (root namePrefix : String) (observe : Bool)
    (freshBanks := true) (admittedByteLoans := false) (hostLayout : Option Layout := none) (inputs : Option InputPlan := none)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) : Result Lowering := do
  let optimized ← Optimizer.run graph root freshBanks policy options
  let graph := optimized.graph
  let layout ← match hostLayout with
    | some layout => pure layout
    | none => Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  let module ← Module.lower optimized root {layout with namePrefix} (inputs.getD optimized.inputs) observe freshBanks admittedByteLoans
  return ⟨module, Emitter.plan module optimized.procedures⟩

end Vive.Core.Native
