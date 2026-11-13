-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Types
import Vive.Core.Native.Frames
import Vive.Core.Native.SignedLanes
import Vive.Core.CallEffects
import Vive.Core.Optimize.CallPlacement

namespace Vive.Core.Native

/-- The checked program, worker ABI and runtime requirements of one C translation unit. -/
structure Module where
  effects : Loops.EffectPlan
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

/-- A private store with bulk resident transfers can replace its flags with
    an exact interval representation. An exposed record, foreign observer or
    host-owned element keeps its existing physical layout. -/
private def intervalStores (graph : Checked) (root : String) (layout : Layout) : Result (List Ty) := do
  if layout.recursiveDrops then return []
  let some entry := graph.findProc? root | return []
  let mut stores := []
  for p in graph.procs do
    -- Relocation only after successful growth is an amortized cold use.
    -- It cannot pay for a different membership representation on every put/take.
    if CallPlacement.relocation p then continue
    let slots := p.decl.slots.toArray
    for ins in p.code do
      let store : Option Nat := match ins with
        | .step (.smoveWithin i ..) .. | .step (.srotate i ..) .. => some i
        | _ => none
      if let some i := store then
        if let .slots ty := slots[i]!.ty then
          if (layout.hostBinding ty).isNone && !stores.contains ty then stores := ty :: stores
  if stores.isEmpty then return []
  let externals := entry :: graph.procs.filter (·.decl.nativeLeaf.isSome)
  let actuals := externals.flatMap fun p => p.decl.args.map (·.ty)
  let exposed ← exposedSlotTypes graph actuals.eraseDups
  return stores.filter (!exposed.contains ·)

def Module.lower (optimized : Optimizer.Program) (root : String) (layout : Layout) (inputs : InputPlan)
    (observe freshBanks admittedByteLoans : Bool) : Result Module := do
  let graph := optimized.graph
  let mut widths := #[]
  let mut fixedReads := false
  let mut fpEnvironment := false
  for proc in graph.procs do
    if let some (.linked w) := proc.decl.nativeLeaf then fpEnvironment := fpEnvironment || w.fp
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
      optimized.procedures.any (fun worker => worker.loops.offers.any fun o => match o.implementation with
        | .lanes plan => SignedLanes.needsShift32 plan | _ => false) then
    widths := widths.push .u32
  let faulty ← graph.faultingProcs
  let runStores ← intervalStores graph root layout
  return {
    effects := optimized.effects, graph, layout := {layout with runStores}, inputs, faulty, widths := widths.toList, fixedReads, fpEnvironment,
    admittedByteLoans, names := graph.procs.map (·.decl.name),
    frames := Frames.lower optimized inputs faulty observe freshBanks}

end Vive.Core.Native
