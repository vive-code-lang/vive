-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Emitter
import Vive.Core.Optimize.Inputs
import Vive.Core.CLayout

namespace Vive.Core.Native

def Lowering.prepare (graph : Checked) (root namePrefix : String) (observe : Bool)
    (freshBanks := true) (admittedByteLoans := false) (hostLayout : Option Layout := none) (inputs : Option InputPlan := none)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (separate := false)
    (imported : String → Nat → CallSummary := fun _ => CallSummary.unknown) (projectedHost := false) : Result Lowering := do
  let optimized ← Optimizer.run graph root freshBanks policy options imported
  let graph := optimized.graph
  let layout ← match hostLayout with
    | some layout => pure layout
    | none => Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  let projectedHost := projectedHost && layout.types.any (fun t => t matches .host _)
  let module ← Module.lower optimized root {layout with namePrefix, separate, projectedHost} (inputs.getD optimized.inputs) observe freshBanks admittedByteLoans
  let frames := Optimizer.Workers.frames graph optimized.procedures module.inputs module.frames.banked
    module.faulty (module.fpEnvironment && module.admittedByteLoans)
  return {toModule := module, workerFrames := frames}

end Vive.Core.Native
