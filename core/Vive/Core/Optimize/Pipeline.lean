-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Program
import Vive.Core.Optimize.Rewrite
import Vive.Core.Optimize.IncomingArity
import Vive.Core.Optimize.Initialization
import Vive.Core.Optimize.Variants
import Vive.Core.Optimize.BitDemand.Calls
import Vive.Core.Optimize.Loops.Plan
import Vive.Core.Optimize.Loops.ReadWidths
import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.Optimize.Elision
import Vive.Core.Optimize.EffectSummary
import Vive.Core.WordNarrow.Plan
import Vive.Core.WordDemand
import Vive.Core.WordInputs.Select

/-! Plan each worker using facts from the reachable, rewritten graph. -/
namespace Vive.Core.Optimizer

/-- A loop-free forwarding worker can guard a literal argument from its callers.
    Check the comparison in SSA, where a later write can invalidate that constant. -/
def argumentTest (p : CheckedProc) (inputs : Loops.Inputs) : Bool :=
  let words := inputs.arguments p.decl.name
  !words.isEmpty && p.code.any fun
    | .step (.cmp _ (.reg r) (.lit _)) .. | .step (.cmp _ (.lit _) (.reg r)) .. =>
      words[r]?.join.isSome
    | _ => false

def queried (p : CheckedProc) (inputs : Loops.Inputs) (bits : BitDemand.Plan) (shared : Bool) : Std.HashMap Nat Bool :=
  if shared then bits.decisions else (SSA.WordFacts.decisions (SSA.WordFacts.contextOf p (inputs.arguments p.decl.name))).run' {}

namespace Planning

/-- Bounds and loop analysis both refer to the same worker in the final graph. -/
structure Worker (graph : Checked) (inputs : InputPlan) extends CallBounds.Worker where
  info : Loops.Info proc
  base : Elision.Simple proc graph inputs

def workers (graph : Checked) (inputs : InputPlan) (options : Options) : List (Worker graph inputs) :=
  let addresses := Elision.AddressPlan.indexed graph inputs
  (CallBounds.plan graph).map fun w =>
    let observe := options.observeBounds == some w.proc.decl.name
    ⟨w, Loops.discover w.proc, Elision.start w.proc graph inputs options.accesses addresses observe⟩

private def chooseInputs (g : Checked) (root : String) (inputs : InputPlan) (effects : EffectPlan) (options : Options)
    (workers : List (Worker g inputs)) : Loops.Inputs :=
  let hasCalls := workers.length > 1
  if workers.any (fun w => !w.info.regions.isEmpty || w.proc.code.any (fun
    | .step (.byteLoad _ _ (.lit _) l) .. => l.bytes > 1 || (hasCalls && options.accesses)
    | .step (.byteStore _ (.lit _) ..) .. => hasCalls && options.accesses
    | .step (.byteLoad _ _ _ l) .. | .step (.octetLoad _ _ _ l) .. => l.bytes > 1
    | .step (.call _ _ _ (_ :: _)) .. => options.accesses
    | _ => false))
    then Loops.Inputs.build g root (some inputs) (Loops.Lanes.Helpers.wordOutputs? effects) effects.procedures.get
    else {}

/-- Interprocedural facts shared by all workers of this graph. -/
structure Context (graph : Checked) (inputs : InputPlan) where
  options : Options
  policy : Loops.PolicyFile
  choices : Std.HashMap String ContextCalls.Choice
  effects : EffectPlan
  words : WordNarrow.Summaries
  arities : Reference.ArityIndex
  caseDecisions : CheckedProc → Array (Option Bool)
  counts : SlotRestore.FieldCounts
  wordInputs : Loops.Inputs
  shortWindows : String → Nat → Nat → Bool
  demands : Std.HashMap String BitDemand.Plan
  extents : Elision.Incoming graph inputs
  storage : Thunk Loops.Storage.Prepared

def context (graph : Checked) (root : String) (inputs : InputPlan) (effects : EffectPlan)
    (workers : List (Worker graph inputs)) (options : Options) (policy : Loops.PolicyFile)
    (choices : Std.HashMap String ContextCalls.Choice) : Context graph inputs :=
  let wordInputs := chooseInputs graph root inputs effects options workers
  let storage := Thunk.mk fun _ =>
    let bounds := Std.HashMap.ofList <| workers.map fun w => (w.proc.decl.name,w.base.bits)
    Loops.Storage.prepare graph root effects bounds
  let sites := deferredIndex fun _ => ContextCalls.CallIndex.forRoot graph root effects.procedures.get
  { options, policy, choices, effects, wordInputs, storage,
    demands := BitDemand.program graph root wordInputs.arguments,
    extents := Elision.incoming graph root inputs (if options.accesses then wordInputs.extents else {}),
    words := WordNarrow.summaries graph effects.procedures,
    arities := Reference.incomingArities graph,
    caseDecisions := if options.variants then Variants.decisions graph.records else fun _ => #[],
    shortWindows := Loops.shortWindows root sites,
    counts := SlotRestore.fieldCounts graph.records }

/-- Preserve one lazy site analysis across planning and emission. -/
@[noinline] private def elementChecks (enabled : Bool) (p : CheckedProc) :=
  Thunk.mk fun _ => if enabled then ElementCheck.sites p else #[]

def Context.plan (ctx : Context graph inputs) (worker : Worker graph inputs) : Procedure := Id.run do
  let w := worker.toWorker
  let options := ctx.options
  let effects := ctx.effects
  let wordInputs := ctx.wordInputs
  let p := w.proc
  let narrow := WordNarrow.selectWith ctx.words p
  let cursors := CursorBounds.select p
  let groups := FixedGroups.Preflight.analyze p
  let arity := (!narrow.isEmpty || !cursors.isEmpty || !groups.isEmpty) && ctx.arities.agrees p
  let window := Window.select p
  let storedWords := StoredWord.analyze p
  let returned := Thunk.mk fun _ => if options.accesses then ReturnBounds.forAccesses p effects.returned inputs else none
  let evidence : Elision.Evidence w := {
    graph, inputs, summary := effects, basic := worker.base, returned, window,
    groups := if arity then groups else [], stored := storedWords, extents := ctx.extents }
  let localBounds := p.code.mapIdx fun pc ins => (Access.atInstr ins).elim BoundsAt.unknown (evidence.local pc)
  let gaps := if options.differenceBounds then GapPlan.planAccesses p (fun pc => localBounds[pc]!.ordinary) else {}
  let bounds := if gaps.certificates.isEmpty && gaps.answers.facts.isEmpty && gaps.additional.isNone then localBounds else localBounds.mapIdx fun pc b =>
    if !b.ordinary && (GapPlan.access pc p.code[pc]!).any gaps.proves then .difference else b
  let checkedInputs := if !w.ranges.guarded.isEmpty && Range.outlinesFallback w.ranges.guards then
    some (if p.decl.body.any (·.tailCall) then [] else WordInputs.select p) else none
  let low := if Parallel.hasGate p then #[] else (WordDemand.analyze p storedWords).elim #[] (·.mask)
  let bitDemand := ctx.demands.getD p.decl.name {}
  let wordDecisions := queried p wordInputs bitDemand (ctx.demands.contains p.decl.name || worker.info.regions.isEmpty && !argumentTest p wordInputs)
  let analysis := Loops.analyze p worker.info effects gaps (fun r => wordInputs.atHeader p r) (fun pc => bounds[pc]!.ordinary) wordDecisions
    (if options.wordGuards then storedWords else none)
  let verifier := evidence.withLoops gaps analysis.facts analysis.entryBounds
  let analysis := {analysis with entryBounds := verifier.entries.pcs}
  let claims := if analysis.entryBounds.isEmpty then bounds else bounds.mapIdx fun pc b =>
    if !b.ordinary && analysis.entryBounds.contains pc then .entry else b
  let elisions := Elision.validate verifier claims
  let bounds := elisions.data
  let proved := fun pc => bounds[pc]!.ordinary
  let recipes := Loops.Recipes.plan analysis.info analysis.facts analysis.definitions.slotTable proved storedWords ctx.effects.procedures
  let knownCells := elementChecks options.elementCheck p
  -- A checked element loan needs no second loop guarded by the same bound.
  let covered (pc : Nat) := proved pc ||
    ((p.code[pc]! matches .step (.borrowCell ..) ..) &&
      knownCells.get[pc]?.join.bind (ElementCheck.Claim.decision true) == some true)
  let loops := Loops.plan graph p analysis recipes ctx.storage ctx.shortWindows elisions.descriptors
    covered (fun r => wordInputs.atHeader p r true)
  let wordDecisions := loops.wordTests.fold (init := wordDecisions) fun m pc => m.insert pc true
  let policy := if ctx.policy.isEmpty then loops.policy else ctx.policy.getD p.decl.name {}
  return {
    toWorker := w, wordDecisions, wordGuards := options.wordGuards, deriveFolds := options.deriveFolds, loopLowering := options.loopLowering,
    inspection := if options.observeBounds == some p.decl.name then
      some ⟨gaps,worker.base.frames,worker.base.sites.get.observed⟩ else none,
    caseDecisions := ctx.caseDecisions p, bitDemand,
    freshOwners := Initialization.select ctx.effects.procedures p, elisions, checkedInputs, bytePrefix := BytePrefix.entry? p, narrowWords := if arity then narrow else {},
    lowWords := ⟨0,low⟩, storedWords,
    callContext := ctx.choices[p.decl.name]?,
    loops := {loops with policy, pairedReads := Loops.pairedReads analysis bitDemand},
    cursors := if arity then cursors else [], vacancies := CursorVacancy.select p graph,
    restores := if options.slotRestore then SlotRestore.plan p ctx.counts else Thunk.pure #[],
    knownCells}

structure Prepared (graph : Checked) where
  inputs : InputPlan
  workers : List (Worker graph inputs)
  facts : Context graph inputs

/-- Close interprocedural facts before choosing which workers to plan. -/
def prepare (stage : CallStage) (root : String) (policy : Loops.PolicyFile)
    (options : Options) (ctx : EffectContext) : Prepared stage.called.graph :=
  let graph := stage.called.graph
  let inputs := InputPlan.analyze graph
  let effects := EffectPlan.build graph inputs ctx
  let ws := workers graph inputs options
  ⟨inputs,ws,context graph root inputs effects ws options policy stage.choices⟩

end Planning

/-- The incoming facts used by this concrete optimizer invocation. -/
def wordInputs (g : Checked) (root : String) (effects : EffectPlan) (options : Options) :=
  let inputs := InputPlan.analyze g
  Planning.chooseInputs g root inputs effects options (Planning.workers g inputs options)

/-- Optimize every concrete Core body at its original checked PCs. Frame and
    target choices consume this result after the interprocedural facts close. -/
def run (graph : Checked) (root : String) (freshBanks := true) (policy : Loops.PolicyFile := {}) (options : Options := {})
    (ctx : EffectContext := {}) : Result Program := do
  let stage ← throughCalls graph root freshBanks options ctx
  let prepared := Planning.prepare stage root policy options ctx
  return ⟨stage.called,prepared.facts.effects,prepared.inputs,prepared.workers.map prepared.facts.plan⟩

/-- Inspect one worker with the same incoming facts as the entire export. -/
def runWorker? (graph : Checked) (root name : String) (policy : Loops.PolicyFile)
    (options : Options) (ctx : EffectContext) : Result (Option Procedure) := do
  let stage ← throughCalls graph root true options ctx
  let prepared := Planning.prepare stage root policy options ctx
  return (prepared.workers.find? (·.proc.decl.name == name)).map prepared.facts.plan

end Vive.Core.Optimizer
