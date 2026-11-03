-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Types
import Vive.Core.Native.Frames
import Vive.Core.Native.SignedLanes
import Vive.Core.CallEffects

namespace Vive.Core.Native

/-- The checked program, worker ABI and runtime requirements of one C translation unit. -/
structure Module where
  graph : Checked
  layout : Layout
  frames : Frames
  inputs : InputPlan
  names : List String
  faulty : List String
  widths : List WordWidth
  fixedReads : Bool
  fpEnvironment : Bool
  admittedByteLoans : Bool

def procName (namePrefix : String) (names : List String) (name : String) :=
  namePrefix ++ "p_" ++ toString (names.idxOf name)

def Module.symbol (m : Module) (name : String) := procName m.layout.namePrefix m.names name

/-- Allocate internal C names outside the module's foreign symbols. -/
def Module.helperSymbols (m : Module) : String → String :=
  let foreigns := m.graph.procs.filterMap (·.decl.foreignSymbol)
  fun suffix => Id.run do
    let mut name := m.layout.namePrefix ++ suffix
    for _ in foreigns do
      if !foreigns.contains name then break
      name := name ++ "_"
    return name

def Module.lower (optimized : Optimizer.Program) (layout : Layout) (inputs : InputPlan)
    (observe freshBanks admittedByteLoans : Bool) : Result Module := do
  let graph := optimized.graph
  let mut widths := #[]
  let mut fixedReads := false
  let mut fpEnvironment := false
  for proc in graph.procs do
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
  if widths.contains .u64 && !widths.contains .u32 &&
      optimized.procedures.any (fun worker => worker.loops.lanes.any SignedLanes.needsShift32) then
    widths := widths.push .u32
  let faulty ← graph.faultingProcs
  return {
    graph, layout, inputs, faulty, widths := widths.toList, fixedReads, fpEnvironment,
    admittedByteLoans, names := graph.procs.map (·.decl.name),
    frames := Frames.lower optimized inputs faulty observe freshBanks}

end Vive.Core.Native
