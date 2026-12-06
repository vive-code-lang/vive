-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.TranslationUnit
import Vive.C.Lanes
import Vive.Core.Native.ScanKernels
import Vive.Core.Tabulate

namespace Vive.Core.Native

def Lowering.protocolOps (l : Lowering) : List Vive.Std.Operation :=
  l.graph.procs.flatMap fun proc => proc.code.toList.filterMap fun
    | .step (.protocol op) .. => some op
    | _ => none

def Lowering.definitions (l : Lowering) (inlineRoot : Option InlineRoot := none)
    (tables : PreparedTables := .empty) (prepared : LinearByteFold.PreparedKernels := fun _ => none)
    (wrappers : List String := []) (direct : String → Bool := fun _ => false)
    (inheritFrom : Option Module := none) (inlineWorkers : Std.HashSet String := {}) : Result (List String) :=
  let plan := l.planWorkers (tables.words l.graph) prepared
  WorkerBody.render plan inlineRoot (Scan.kernelDefinitions l.toModule) wrappers direct inheritFrom
    (plan.requestedInlines inlineWorkers)

def Lowering.wordHelpers (l : Lowering) : List String :=
  l.widths.map (C.signedHelper l.layout.namePrefix) ++
    l.lanes.map fun (op,width) => C.laneHelper l.layout.namePrefix op width

def Lowering.render (l : Lowering) (inlineRoot : Option InlineRoot := none)
    (tables : PreparedTables := .empty) (prepared : LinearByteFold.PreparedKernels := fun _ => none)
    (wrappers : List String := []) (boundary : List Ty := [])
    (providerIncludes : List String := []) (inlineWorkers : Std.HashSet String := {}) : Result C.TranslationUnit := do
  return ⟨[← l.layout.emit l.graph boundary providerIncludes] ++ l.wordHelpers,
          ← l.definitions inlineRoot tables prepared wrappers (inlineWorkers := inlineWorkers)⟩

end Vive.Core.Native
