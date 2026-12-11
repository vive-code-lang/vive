-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.WorkerControls
import Vive.Core.CLayout.Types
import Vive.Core.DebugInfo
import Vive.Core.Native.Frames
import Vive.Core.Native.SignedLanes.Widths
import Vive.Core.CallEnvironment
import Vive.Core.CallEffects
import Vive.Core.Optimize.CallPlacement

namespace Vive.Core.Native

/-- The caller determines which worker preconditions hold throughout a unit. -/
inductive CallBoundary where
  | bare
  | host
  | worker (strict : Bool)

def CallBoundary.admitsByteLoans (boundary : CallBoundary) := !(boundary matches .bare)

/-- The provider owns the prefix of computed results. When complete,
    every remaining ordinal produces ordinary refusal. -/
structure RowImage where
  width? : Option WordWidth := none
  count : Nat
  complete : Bool := false
  internal : Bool := false
  deriving Inhabited

def RowImage.symbol (image : RowImage) (name : String) :=
  match image.width? with
  | none => s!"vv_rows_{image.count}_{name}"
  | some width => s!"vv_words_{width.bits}_{image.count}_{name}"

/-- The checked program, worker ABI and runtime requirements of one C translation unit. -/
structure Module where
  effects : EffectPlan
  graph : Checked
  layout : Layout
  frames : Frames
  inputs : InputPlan
  zeroInputs : Thunk ContextCalls.ZeroInputs := Thunk.mk fun _ => {}
  procedureIds : Std.HashMap String Nat
  debugInfo : Option DebugInfo := none
  localSymbols : Array String := #[]
  rowImage? : String → Option RowImage := fun _ => none
  faulty : List String
  widths : List WordWidth
  lanes : List (IR.LaneOp × IR.LaneWidth)
  fixedReads : Bool
  /-- The translation unit needs IEEE support, including inside scopes. -/
  fpEnvironment : Bool
  /-- Some path needs default controls before entering a protected callback. -/
  entryFP : Bool
  controls : Option WorkerControls := none
  effectfulDrops : Option (Ty → Bool) := none
  /-- The caller has admitted default controls and every intervening call preserves them. -/
  admittedFP : Bool := false
  admittedByteLoans : Bool

private def symbolAt (namePrefix : String) (id : Nat) := namePrefix ++ "p_" ++ toString id

def procName (namePrefix : String) (names : List String) (name : String) := symbolAt namePrefix (names.idxOf name)

def Module.procedureId (m : Module) (name : String) :=
  match m.procedureIds[name]? with
  | some i => i
  | none => m.graph.procs.length

/-- The numeric position distinguishes specializations and private procedures
    even when their human-readable C suffixes coincide. -/
def readableSuffix (name : String) : String :=
  name.map fun c => if c.isAlphanum || c == '_' then c else '_'

def Module.symbol (m : Module) (name : String) : String :=
  let id := m.procedureId name
  if m.localSymbols.isEmpty then symbolAt m.layout.namePrefix id else m.localSymbols[id]!

def Module.withDebug (m : Module) (info : DebugInfo) : Module :=
  let names := m.graph.procs.toArray.mapIdx fun i q =>
    symbolAt m.layout.namePrefix i ++ "_" ++ readableSuffix q.decl.sourceName
  {m with debugInfo := some info, localSymbols := names}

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
  if (graph.findProc? root).isNone then return []
  let mut stores := []
  for p in graph.procs do
    -- Relocation only after successful growth is an amortized cold use.
    -- It cannot pay for a different membership representation on every put/take.
    let relocation := Thunk.mk fun _ => CallPlacement.relocation p
    let slots := Thunk.mk fun _ => p.decl.slots.toArray
    for ins in p.code do
      let store : Option Nat := match ins with
        | .step (.smoveWithin i ..) .. | .step (.srotate i ..) .. => some i
        | _ => none
      if let some i := store then
        if let .slots ty := slots.get[i]!.ty then
          if !stores.contains ty && !layout.layoutAllocator ty && !relocation.get then stores := ty :: stores
  if stores.isEmpty then return []
  let isEntry := (graph.entryIndex root).contains
  let externals := graph.procs.filter fun p => p.decl.nativeLeaf.isSome || isEntry p.decl.name
  let actuals := externals.flatMap fun p => p.decl.args.map (·.ty)
  let exposed ← exposedSlotTypes graph actuals.eraseDups
  return stores.filter (!exposed.contains ·)

def Module.lower (optimized : Optimizer.Program) (root : String) (layout : Layout) (inputs : InputPlan)
    (observe freshBanks : Bool) (boundary : CallBoundary) (reportBanks := false) : Result Module := do
  let graph := optimized.graph
  let mut widths := #[]
  let mut lanes := #[]
  let mut fixedReads := false
  let mut fpEnvironment := boundary matches .worker true
  for proc in graph.procs do
    if let some (.linked w) := proc.decl.nativeLeaf then fpEnvironment := fpEnvironment || w.fp
    let mut hasArithmetic := false
    for ins in proc.code do
      match ins with
      | .step (.bin (.lanes op width) ..) .. =>
        unless lanes.contains (op,width) do lanes := lanes.push (op,width)
      | .step (.bin (.ashr width) ..) .. =>
        unless widths.contains width do widths := widths.push width
      | .step (.load _ _ (.lit _)) .. => fixedReads := true
      | .step (.scalar _ op) .. => if op.arithmetic then hasArithmetic := true
      | _ => pure ()
    if hasArithmetic && !fpEnvironment then
      fpEnvironment := (← proc.reachable).any fun
        | (.step (.scalar _ op) .., _) => op.arithmetic
        | _ => false
  if !widths.contains .u32 &&
      optimized.procedures.any (fun worker => worker.loops.offers.any fun o => match o.implementation with
        | .lanes plan => SignedLanes.needsShift32 plan
        | .callLanes choices => choices.arms.any SignedLanes.needsShift32
        | .splitLanes s => s.arms.any SignedLanes.needsShift32
        | _ => false) then
    widths := widths.push .u32
  let faulty ← graph.faultingProcs
  let frames := Frames.lower optimized inputs faulty observe freshBanks reportBanks
  let interacting ← if graph.procs.any (fun q => q.decl.body.any (·.totalFork)) then
      pure (← graph.callRestrictions [] .isolated).blocked
    else pure {}
  let runStores ← intervalStores graph root layout
  -- A host checks reachable arithmetic. A linked worker inherits its ABI
  -- requirement. A Rust projection can change controls inside either body.
  let entryFP ← if boundary matches .worker true then pure true
    else if fpEnvironment then CallEnvironment.entryRequiresFP graph root else pure false
  let admittedFP := entryFP && !(layout.viewABI matches .callbacks) &&
    (boundary matches .host | .worker true)
  let effectfulDrops := DropEffects.index graph.records
  let controls ← if fpEnvironment && graph.procs.any (·.decl.foreignMode.scopesControls) then
      some <$> WorkerControls.plan graph root entryFP false effectfulDrops
    else pure none
  let admittedByteLoans := boundary.admitsByteLoans
  return {
    effects := optimized.effects, graph, layout := {layout with runStores}, inputs, faulty, widths := widths.toList, lanes := lanes.toList, fixedReads, fpEnvironment, entryFP,
    admittedFP, admittedByteLoans, controls, effectfulDrops, procedureIds := graph.procs.zipIdx.foldr (fun (p,i) ids => ids.insert p.decl.name i) {},
    zeroInputs := Thunk.mk (fun _ => ContextCalls.zeroInputs graph root),
    frames := {frames with interacting}}

end Vive.Core.Native
