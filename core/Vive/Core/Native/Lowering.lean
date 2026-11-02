-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.TranslationUnit
import Vive.Core.Native.Workers
import Vive.Core.Native.WorkerBody
import Vive.Core.Tabulate
import Vive.Core.Optimize.Inputs
import Vive.Core.CLayout

namespace Vive.Core.Native

/-- Collect the symbol widths and fixed-read policy in the same pass over the
    specialized procedures. Dynamic-only span searches retain their usual ABI code. -/
def exportUses (p : Checked) : Result (List WordWidth × Bool × Bool) := do
  let mut widths := #[]
  let mut fixedReads := false
  let mut fpEnvironment := false
  for proc in p.procs do
    let mut hasArithmetic := false
    for ins in proc.code do
      match ins with
      | .step (.bin (.ashr width) ..) .. =>
        unless widths.contains width do widths := widths.push width
      | .step (.load _ _ (.lit _)) .. => fixedReads := true
      | .step (.scalar _ op) .. => if op.arithmetic then hasArithmetic := true
      | _ => pure ()
    if hasArithmetic && !fpEnvironment then
      fpEnvironment := (← proc.reachable).any fun
        | (.step (.scalar _ op) .., _) => op.arithmetic
        | _ => false
  return (widths.toList, fixedReads, fpEnvironment)

/-- A concrete entry fixes the C types, argument passing, optional bank
    addresses and optimization plans before any procedure is rendered. -/
structure Lowering where
  graph : Checked
  layout : Layout
  frames : Frames
  inputs : InputPlan
  names : List String
  faulty : List String
  emitters : List Emitter
  widths : List WordWidth
  fixedReads : Bool
  ieee : Bool

private def Lowering.atLayout (optimized : Optimizer.Program) (layout : Layout) (inputs : InputPlan)
    (observe freshBanks admittedByteLoans : Bool) : Result Lowering := do
  let graph := optimized.graph
  let (widths, fixedReads, ieee) ← exportUses graph
  let names := graph.procs.map (·.decl.name)
  let faulty ← graph.faultingProcs
  let frames := Frames.lower optimized inputs faulty observe freshBanks
  let emitters := Emitter.plan graph layout names faulty ieee admittedByteLoans optimized.procedures inputs frames
  return {graph, layout, inputs, names, faulty, frames, emitters, widths, fixedReads, ieee}

def Lowering.protocolOps (l : Lowering) : List Vive.Std.Operation :=
  l.graph.procs.flatMap fun proc => proc.code.toList.filterMap fun
    | .step (.protocol op) .. => some op
    | _ => none

def Lowering.prepare (graph : Checked) (root namePrefix : String) (observe : Bool)
    (freshBanks := true) (admittedByteLoans := false) (hostLayout : Option Layout := none) (inputs : Option InputPlan := none) : Result Lowering := do
  let optimized ← Optimizer.run graph root freshBanks
  let graph := optimized.graph
  let layout ← match hostLayout with
    | some layout => pure layout
    | none => Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  atLayout optimized {layout with namePrefix} (inputs.getD optimized.inputs) observe freshBanks admittedByteLoans

def Lowering.definitions (l : Lowering) (inlineRoot : Option String := none)
    (tables : PreparedTables := .empty) (prepared : LinearByteFold.PreparedKernels := fun _ => none) :
    Result (List String) :=
  WorkerBody.render l.graph l.emitters inlineRoot (tables.words l.graph) prepared

def Lowering.render (l : Lowering) (inlineRoot : Option String := none)
    (tables : PreparedTables := .empty) (prepared : LinearByteFold.PreparedKernels := fun _ => none) :
    Result C.TranslationUnit := do
  return ⟨[← l.layout.emit l.graph] ++ l.widths.map (C.signedHelper l.layout.namePrefix),
          ← l.definitions inlineRoot tables prepared⟩

end Vive.Core.Native
