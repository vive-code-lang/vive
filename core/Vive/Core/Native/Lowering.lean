-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.TranslationUnit
import Vive.Core.Native.Workers
import Vive.Core.Native.WorkerBody
import Vive.Core.Tabulate
import Vive.Core.Optimize.Inputs
import Vive.Core.CLayout

namespace Vive.Core.Native

def Lowering.protocolOps (l : Lowering) : List Vive.Std.Operation :=
  l.graph.procs.flatMap fun proc => proc.code.toList.filterMap fun
    | .step (.protocol op) .. => some op
    | _ => none

def Lowering.prepare (graph : Checked) (root namePrefix : String) (observe : Bool)
    (freshBanks := true) (admittedByteLoans := false) (hostLayout : Option Layout := none) (inputs : Option InputPlan := none)
    (policy : Loops.PolicyFile := {}) : Result Lowering := do
  let optimized ← Optimizer.run graph root freshBanks policy
  let graph := optimized.graph
  let layout ← match hostLayout with
    | some layout => pure layout
    | none => Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  let module ← Module.lower optimized root {layout with namePrefix} (inputs.getD optimized.inputs) observe freshBanks admittedByteLoans
  return ⟨module, Emitter.plan module optimized.procedures⟩

def Lowering.definitions (l : Lowering) (inlineRoot : Option String := none)
    (tables : PreparedTables := .empty) (prepared : LinearByteFold.PreparedKernels := fun _ => none) :
    Result (List String) :=
  WorkerBody.render l inlineRoot (tables.words l.graph) prepared

def Lowering.render (l : Lowering) (inlineRoot : Option String := none)
    (tables : PreparedTables := .empty) (prepared : LinearByteFold.PreparedKernels := fun _ => none) :
    Result C.TranslationUnit := do
  return ⟨[← l.layout.emit l.graph] ++ l.widths.map (C.signedHelper l.layout.namePrefix),
          ← l.definitions inlineRoot tables prepared⟩

end Vive.Core.Native
