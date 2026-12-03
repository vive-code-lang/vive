-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Emitter
import Vive.Core.Optimize.Inputs
import Vive.Core.CLayout
import Vive.HostView.Invalidation

namespace Vive.Core.Native

def Lowering.prepare (graph : Checked) (root namePrefix : String) (observe : Bool)
    (freshBanks := true) (admittedByteLoans := false) (hostLayout : Option Layout := none) (inputs : Option InputPlan := none)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (separate := false)
    (imported : String → Nat → CallSummary := fun _ => CallSummary.unknown) (viewABI : HostView.ABI := .direct none)
    (reportBanks := false) : Result Lowering := do
  if let some binding := viewABI.cBinding? then HostView.checkInvalidation graph root binding.preserves
  let ctx : EffectContext := {lookup := imported, isCallback := viewABI.isCallback}
  let optimized ← Optimizer.run graph root freshBanks policy options ctx
  let graph := optimized.graph
  let layout ← match hostLayout with
    | some layout => pure layout
    | none => Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  let viewABI := if layout.types.any (fun t => t matches .host _) then viewABI else .direct none
  if let some binding := viewABI.cBinding? then binding.validate layout.hostViews
  let module ← Module.lower optimized root {layout with namePrefix, separate, viewABI} (inputs.getD optimized.inputs) observe freshBanks admittedByteLoans reportBanks
  let module := options.debugInfo.elim module module.withDebug
  let frames := Optimizer.Workers.frames graph optimized.procedures module.inputs module.frames.banked
    module.faulty (module.fpEnvironment && module.admittedByteLoans)
  return {toModule := module, workerFrames := frames}

end Vive.Core.Native
