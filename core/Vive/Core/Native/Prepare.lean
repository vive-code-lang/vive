-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Pipeline
import Vive.Core.Native.Emitter
import Vive.Core.Optimize.Workers
import Vive.Core.Native.DescriptorPlacement
import Vive.Core.Optimize.Inputs
import Vive.Core.CLayout
import Vive.HostView.Invalidation

namespace Vive.Core.Native

def CallBoundary.context (boundary : CallBoundary)
    (imported : String → Nat → CallSummary) (abi : HostView.ABI) : EffectContext :=
  { lookup := imported, isCallback := abi.isCallback,
    admittedFields := if abi matches .callbacks then false else boundary.admitsByteLoans }

def Lowering.prepare (graph : Checked) (root namePrefix : String) (observe : Bool)
    (freshBanks := true) (boundary : CallBoundary := .bare) (hostLayout : Option Layout := none) (inputs : Option InputPlan := none)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (separate := false)
    (imported : String → Nat → CallSummary := fun _ => CallSummary.unknown) (viewABI : HostView.ABI := .direct none)
    (reportBanks := false) (rowImage? : String → Option RowImage := fun _ => none) : Result Lowering := do
  if let some binding := viewABI.cBinding? then HostView.checkInvalidation graph root binding.preserves
  let ctx := { boundary.context imported viewABI with
    imageCount? := fun name => (rowImage? name).map (·.count) }
  let optimized ← Optimizer.run graph root freshBanks policy options ctx
  let graph := optimized.graph
  let layout ← match hostLayout with
    | some layout => pure layout
    | none => Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  let viewABI := if layout.types.any (fun t => t matches .host _) then viewABI else .direct none
  if let some binding := viewABI.cBinding? then binding.validate layout.hostViews
  let passing := inputs.getD (DescriptorPlacement.place graph optimized.inputs)
  let module ← Module.lower optimized root {layout with namePrefix, separate, viewABI} passing observe freshBanks boundary reportBanks
  let module := options.debugInfo.elim module module.withDebug
  let frames := Optimizer.Workers.frames graph optimized.procedures module.inputs module.frames.banked
    module.faulty module.admittedFP
  return {toModule := {module with rowImage?}, workerFrames := frames}

def Lowering.protocolOps (l : Lowering) : List Vive.Std.Operation :=
  l.graph.procs.flatMap fun proc => proc.code.toList.filterMap fun
    | .step (.protocol op) .. => some op
    | _ => none

end Vive.Core.Native
