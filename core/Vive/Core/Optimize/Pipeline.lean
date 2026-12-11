-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.Optimize.PredicateBranches
import Vive.Core.Optimize.IncomingArity
import Vive.Core.Optimize.Options
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.Calls
import Vive.Core.Optimize.Initialization
import Vive.Core.Optimize.Borrows
import Vive.Core.Optimize.FixedScalars
import Vive.Core.Optimize.Variants
import Vive.Core.Optimize.BitDemand.Calls
import Vive.Core.Optimize.Loops.ReadWidths
import Vive.Core.Optimize.Loops.Inputs
import Vive.Core.Optimize.Elision
import Vive.Core.Optimize.EffectSummary
import Vive.Core.BytePrefix
import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.Optimize.ElementCheck
import Vive.Core.CursorBounds
import Vive.Core.WordNarrow
import Vive.Core.WordDemand
import Vive.Core.LowWordPlan
import Vive.Core.WordInputs.Select

namespace Vive.Core.Optimizer

structure Inspection (p : CheckedProc) where
  differences : GapPlan.Plan p
  frames : Elision.Frames
  accesses : Elision.Rows

structure Procedure extends CallBounds.Worker where
  wordGuards : Bool := true
  deriveFolds : Bool := true
  loopLowering : Bool := true
  inspection : Option (Inspection proc) := none
  caseDecisions : Array (Option Bool) := #[]
  bitDemand : BitDemand.Plan := {}
  wordDecisions : Std.HashMap Nat Bool := {}
  callContext : Option ContextCalls.Choice := none
  freshOwners : Initialization.Plan := {}
  elisions : Elision.Table toWorker
  checkedInputs : Option (List Nat)
  bytePrefix : Option (BytePrefix.Entry proc)
  narrowWords : WordNarrow.Selection
  lowCandidates : List Nat
  lowWords : Std.HashSet Nat
  storedWords : StoredWord.Plan proc
  loops : Loops.Plans proc storedWords
  cursors : CursorBounds.Plan proc
  vacancies : CursorVacancy.Plan proc
  restores : Thunk (Array (Option SlotRestore.Vacancy))
  knownCells : Thunk (Array (Option ElementCheck.Claim)) := Thunk.pure #[]

def Procedure.readField (w : Procedure) (pc : Nat) (layout : ByteLayout) : BitDemand.Footprint :=
  if w.loops.pairedReads.contains pc then .full layout else w.bitDemand.read pc layout

def Procedure.bounds (p : Procedure) := p.elisions.data

/-- The constant outcome of an ordinary word comparison, in emission order. -/
@[inline] def Procedure.wordDecision? (p : Procedure) (pc : Nat) (cmp : Cmp) (x y : Arg) : Option Bool :=
  if x == y then some (cmp.eval 0 0) else
  p.wordDecisions[pc]? <|>
    if p.wordGuards && p.storedWords.isSome then p.storedWords.comparison? pc cmp x y else none

def Procedure.inBounds (p : Procedure) (pc : Nat) (body := Body.ordinary) : Bool :=
  p.elisions.at pc body

def queried (p : CheckedProc) (inputs : Loops.Inputs) (bits : BitDemand.Plan) (shared : Bool) : Std.HashMap Nat Bool :=
  if shared then bits.decisions else (SSA.WordFacts.decisions (SSA.WordFacts.contextOf p (inputs.arguments p.decl.name))).run' {}

private def plan (graph : Checked) (words : WordNarrow.Summaries) (arities : Reference.ArityIndex)
    (procedures : Thunk (Std.HashMap String CheckedProc)) (inputs : InputPlan) (effects : EffectPlan)
    (storageProofs : Thunk Loops.Storage.Prepared) (counts : SlotRestore.FieldCounts)
    (wordInputs : Loops.Inputs) (extents : Elision.Incoming graph inputs) (demands : Std.HashMap String BitDemand.Plan)
    (w : CallBounds.Worker) (info : Loops.Info w.proc) (base : Elision.Simple w.proc graph inputs) (options : Options) : Procedure := Id.run do
  let p := w.proc
  let narrow := WordNarrow.selectWith words p
  let cursors := CursorBounds.select p
  let groups := FixedGroups.Preflight.analyze p
  let arity := (!narrow.isEmpty || !cursors.isEmpty || !groups.isEmpty) && arities.agrees p
  let window := Window.select p
  let storedWords := StoredWord.analyze p
  let returned := Thunk.mk fun _ => if options.accesses then ReturnBounds.carry p effects.returned inputs else none
  let evidence : Elision.Evidence w := {
    graph, inputs, summary := effects, basic := base, returned, window,
    groups := if arity then groups else [], stored := storedWords, extents }
  let localBounds := p.code.mapIdx fun pc ins => (Access.atInstr ins).elim BoundsAt.unknown (evidence.local pc)
  let gaps := if options.differenceBounds then GapPlan.planAccesses p (fun pc => localBounds[pc]!.ordinary) else {}
  let bounds := if gaps.certificates.isEmpty && gaps.answers.facts.isEmpty && gaps.additional.isNone then localBounds else localBounds.mapIdx fun pc b =>
    if !b.ordinary && (GapPlan.access pc p.code[pc]!).any gaps.proves then .difference else b
  let checkedInputs := if !w.ranges.guarded.isEmpty && Range.outlinesFallback w.ranges.guards then
    some (if p.decl.body.any (·.tailCall) then [] else WordInputs.select p) else none
  let joined := Parallel.hasGate p
  let low := if joined then [] else LowWord.select p
  let storage := if joined then low else (WordDemand.analyze p storedWords).elim low fun c =>
    if low.all (WordDemand.narrow c.mask) then c.locals else low
  let bitDemand := demands.getD p.decl.name {}
  let wordDecisions := queried p wordInputs bitDemand (demands.contains p.decl.name || info.regions.isEmpty)
  let analysis := Loops.analyze p info effects gaps (fun r => wordInputs.atHeader p r) (fun pc => bounds[pc]!.ordinary) wordDecisions
    (if options.wordGuards then storedWords else none)
  let verifier := evidence.withLoops gaps analysis.facts analysis.entryBounds
  let analysis := {analysis with entryBounds := verifier.entries.pcs}
  let claims := if analysis.entryBounds.isEmpty then bounds else bounds.mapIdx fun pc b =>
    if !b.ordinary && analysis.entryBounds.contains pc then .entry else b
  let elisions := Elision.validate verifier claims
  let bounds := elisions.data
  let recipes := Loops.Recipes.plan p analysis.info (bounds.map (·.ordinary)) storedWords low procedures
  let loops := Loops.plan graph p analysis recipes effects storageProofs elisions.descriptors
    (fun pc => bounds[pc]!.ordinary) (fun r => wordInputs.atHeader p r true)
  let wordDecisions := loops.wordTests.fold (init := wordDecisions) fun m pc => m.insert pc true
  return {
    toWorker := w, wordDecisions, wordGuards := options.wordGuards, deriveFolds := options.deriveFolds, loopLowering := options.loopLowering,
    inspection := if options.observeBounds == some p.decl.name then
      some ⟨gaps,base.frames,base.sites.get.observed⟩ else none,
    caseDecisions := if options.variants then Variants.decisions graph.records p else #[], bitDemand,
    freshOwners := Initialization.select procedures p, elisions, checkedInputs, bytePrefix := BytePrefix.entry? p, narrowWords := if arity then narrow else {},
    lowCandidates := low, lowWords := .ofList storage, storedWords,
    loops := {loops with pairedReads := Loops.pairedReads analysis bitDemand},
    cursors := if arity then cursors else [], vacancies := CursorVacancy.select p graph,
    restores := if options.slotRestore then SlotRestore.plan p counts else Thunk.pure #[],
    knownCells := Thunk.mk fun _ => if options.elementCheck then ElementCheck.sites p else #[]}

structure Program extends CallPlan where
  effects : EffectPlan
  inputs : InputPlan
  procedures : List Procedure

def retainedInputs (graph : Checked) : InputPlan :=
  if graph.procs.any (fun q => q.code.any (fun i => i matches .step (.call ..) ..)) then InputPlan.analyze graph else {}

inductive RewriteStage where
  | input | borrows | constants | accesses
  deriving BEq

def RewriteStage.parse? : String → Option RewriteStage
  | "input" => some .input | "borrows" => some .borrows | "constants" => some .constants
  | "accesses" => some .accesses | _ => none

def lowerAccesses (q : CheckedProc) (inputs : InputPlan) (effects : EffectPlan) : CheckedProc := Id.run do
  let some flow := q.graph.flow.get.toOption | return q
  if flow.calls.isEmpty then return q
  let arms := Thunk.mk fun _ => Parallel.workerCalls q
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    let .step (.call name [] args []) yes no := q.code[pc] | continue
    let some r := effects.exactAccess? name | continue
    if arms.get.contains pc then continue
    let some op := r.apply args | continue
    code := code.set! pc (.step op yes no)
    changed := true
  return if changed then q.withCode code (inputs.getD · []) else q

/-- A probe stops at the same rewrite boundary used by ordinary compilation.
    The default path retains only the current graph. -/
def rewriteThrough (q : CheckedProc) (inputs : InputPlan) (effects : EffectPlan)
    (o : Options) (stage := RewriteStage.accesses) : Result CheckedProc := do
  if stage == .input then return q
  let stable? := effects.stableFields? q.decl.name
  let q := if o.borrows then
    Borrows.lower q inputs (fun name => effects.summary name) stable?
    else q
  if stage == .borrows then return q
  let q := if o.constants then PredicateBranches.lower (constants q inputs stable?) (inputs.getD · []) else q
  if stage == .constants then return q
  if o.accesses then
    let q := FixedScalars.lower q (inputs.getD · [])
    simplifyAccesses (lowerAccesses q inputs effects) inputs effects
  else prune q

structure CallStage where
  called : CallPlan
  choices : Std.HashMap String ContextCalls.Choice

def throughCalls (graph : Checked) (root : String) (freshBanks : Bool) (options : Options)
    (ctx : EffectContext := {}) : Result CallStage := do
  let retained := retainedInputs graph
  let effects := EffectPlan.build graph retained ctx
  let procs ← graph.procs.mapM fun q => rewriteThrough q retained effects options
  let rewritten := {graph with procs}
  let specialized := if options.contexts then ContextCalls.prepare rewritten root retained else ⟨rewritten,{}⟩
  let called ← calls specialized.graph root freshBanks
  return ⟨called,specialized.choices⟩

private abbrev Workers (g : Checked) (inputs : InputPlan) :=
  List (Sigma fun w : CallBounds.Worker => Loops.Info w.proc × Elision.Simple w.proc g inputs)

private def prepareBounds (g : Checked) (inputs : InputPlan) (options : Options) : Workers g inputs :=
  let lookup := CallFrame.bodies g
  (CallBounds.plan g).map fun w =>
    let observe := options.observeBounds == some w.proc.decl.name
    (⟨w, Loops.discover w.proc, Elision.start w.proc g inputs options.accesses ⟨lookup,rfl⟩ observe⟩ :
      Sigma fun w : CallBounds.Worker => Loops.Info w.proc × Elision.Simple w.proc g inputs)

private def chooseInputs (g : Checked) (root : String) (inputs : InputPlan) (effects : EffectPlan) (options : Options)
    (workers : Workers g inputs) : Loops.Inputs :=
  let hasCalls := workers.length > 1
  if workers.any (fun w => !w.2.1.regions.isEmpty || w.1.proc.code.any (fun
    | .step (.byteLoad _ _ (.lit _) l) .. => l.bytes > 1 || (hasCalls && options.accesses)
    | .step (.byteStore _ (.lit _) ..) .. => hasCalls && options.accesses
    | .step (.byteLoad _ _ _ l) .. | .step (.octetLoad _ _ _ l) .. => l.bytes > 1
    | .step (.call _ _ _ (_ :: _)) .. => options.accesses
    | _ => false))
    then Loops.Inputs.build g root (some inputs) (Loops.Lanes.Helpers.wordOutputs? effects) else {}

/-- The incoming facts used by this concrete optimizer invocation. -/
def wordInputs (g : Checked) (root : String) (effects : EffectPlan) (options : Options) :=
  let inputs := InputPlan.analyze g
  chooseInputs g root inputs effects options (prepareBounds g inputs options)

/-- Optimize every concrete Core body at its original checked PCs. Frame and
    target choices consume this result after the interprocedural facts close. -/
def run (graph : Checked) (root : String) (freshBanks := true) (policy : Loops.PolicyFile := {}) (options : Options := {})
    (ctx : EffectContext := {}) : Result Program := do
  let ⟨called,choices⟩ ← throughCalls graph root freshBanks options ctx
  let inputs := InputPlan.analyze called.graph
  let effects := EffectPlan.build called.graph inputs ctx
  let workers := prepareBounds called.graph inputs options
  let wordInputs := chooseInputs called.graph root inputs effects options workers
  let demands := BitDemand.program called.graph root wordInputs.arguments
  let extents := Elision.incoming called.graph root inputs (if options.accesses then wordInputs.extents else {})
  let storage := Thunk.mk fun _ =>
    let bounds := Std.HashMap.ofList <| workers.map fun w => (w.1.proc.decl.name,w.2.2.bits)
    Loops.Storage.prepare called.graph root effects bounds
  let words := WordNarrow.summaries called.graph
  let arities := Reference.incomingArities called.graph
  let byName := Thunk.mk fun _ => called.graph.proceduresByName
  let counts := SlotRestore.fieldCounts called.graph.records
  let procedures := workers.map fun ⟨w,info,base⟩ =>
    plan called.graph words arities byName inputs effects storage counts wordInputs extents demands w info base options
  let procedures := procedures.map fun w =>
    {w with callContext := choices[w.proc.decl.name]?}
  let procedures := if policy.isEmpty then procedures else procedures.map fun w =>
    let policy := policy.getD w.proc.decl.name {}
    {w with loops := {w.loops with policy}}
  return ⟨called,effects,inputs,procedures⟩


theorem run_effects (ran : run graph root fresh policy options ctx = .ok result) :
    result.effects = EffectPlan.build result.graph (InputPlan.analyze result.graph) ctx := by
  obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok ran
  cases done
  rfl

def WordPlan (graph : Checked) (root : String) (inputs : Loops.Inputs) (w : Procedure) :=
  let demand := BitDemand.program graph root inputs.arguments
  let basis := queried w.proc inputs w.bitDemand (demand.contains w.proc.decl.name || (Loops.discover w.proc).regions.isEmpty)
  w.bitDemand = demand.getD w.proc.decl.name {} ∧ w.wordDecisions = w.loops.wordTests.fold (init := basis) (fun m pc => m.insert pc true)

structure CursorPlan (graph : Checked) (w : Procedure) : Prop where
  arity : Reference.incomingArity graph w.proc = false → w.cursors = []
  vacancies : w.vacancies = CursorVacancy.select w.proc graph

private structure PlanFacts (graph : Checked) (root : String) (inputs : InputPlan)
    (summaries : EffectPlan) (options : Options) (w : Procedure) : Prop where
  member : w.toWorker ∈ CallBounds.plan graph
  bounds : w.elisions.Issued graph root inputs summaries
  tags : w.caseDecisions = (if options.variants then Variants.decisions graph.records w.proc else #[])
  words : WordPlan graph root (wordInputs graph root summaries options) w
  compaction : CursorPlan graph w
  restores : w.restores = if options.slotRestore then
    SlotRestore.plan w.proc (SlotRestore.fieldCounts graph.records) else Thunk.pure #[]
  knownCells : w.knownCells.get = if options.elementCheck then ElementCheck.sites w.proc else #[]
  fresh : w.freshOwners = Initialization.select (Thunk.mk fun _ => graph.proceduresByName) w.proc

/-- Prove both policy branches over an arbitrary procedure list so the
    tactic need not substitute the entire optimization plan in each branch. -/
private theorem selected_data (choices : Std.HashMap String ContextCalls.Choice) (policy : Loops.PolicyFile)
    (procedures : List Procedure)
    (valid : ∀ w ∈ procedures, PlanFacts graph root inputs summaries options w)
    (member : w ∈ (let selected := procedures.map fun q => {q with callContext := choices[q.proc.decl.name]?}
                   if policy.isEmpty then selected else selected.map fun q =>
                     {q with loops := {q.loops with policy := policy.getD q.proc.decl.name {}}})) :
    PlanFacts graph root inputs summaries options w := by
  dsimp only at member
  split at member
  · obtain ⟨q,h,rfl⟩ := List.mem_map.mp member
    obtain ⟨sel,b,v,words,cur,slots,known,f⟩ := valid q h
    exact ⟨sel,b,v,words,⟨cur.arity,cur.vacancies⟩,slots,known,f⟩
  · obtain ⟨_,fromWorker,rfl⟩ := List.mem_map.mp member
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp fromWorker
    obtain ⟨sel,b,v,words,cur,slots,known,f⟩ := valid q h
    exact ⟨sel,b,v,words,⟨cur.arity,cur.vacancies⟩,slots,known,f⟩

private theorem worker_properties (member : w ∈ CallBounds.plan graph) :
    let words := wordInputs graph extents.root summaries options
    let demands := BitDemand.program graph extents.root words.arguments
    PlanFacts graph extents.root inputs summaries options
      (plan graph (WordNarrow.summaries graph) (Reference.incomingArities graph)
        (Thunk.mk fun _ => graph.proceduresByName) inputs summaries storage
        (SlotRestore.fieldCounts graph.records) words extents demands
        w (Loops.discover w.proc) base options) :=
  by
    refine ⟨member,⟨_,_,rfl,rfl,rfl,rfl,rfl⟩,rfl,⟨rfl,rfl⟩,⟨?_,rfl⟩,rfl,rfl,rfl⟩
    intro bad
    change Reference.incomingArity graph w.proc = false at bad
    change (if _ && (Reference.incomingArities graph).agrees w.proc then _ else []) = []
    rw [Reference.incomingArities_eq,bad,Bool.and_false]
    rfl

/-- Only the transformed graph supplies the facts consumed by its workers.
    Context and schedule selection preserve each worker's access table. -/
private theorem run_data (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) :
    PlanFacts result.graph root (InputPlan.analyze result.graph)
      (EffectPlan.build result.graph (InputPlan.analyze result.graph) ctx) options w := by
  obtain ⟨⟨called,choices⟩,_,done⟩ := Result.bind_ok ran
  cases done
  refine selected_data choices policy _ ?_ member
  intro q h
  obtain ⟨_,fromBase,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,selected,rfl⟩ := List.mem_map.mp fromBase
  let inputs := InputPlan.analyze called.graph
  let effects := EffectPlan.build called.graph inputs ctx
  let args := wordInputs called.graph root effects options
  let extents := Elision.incoming called.graph root inputs (if options.accesses then args.extents else {})
  exact worker_properties (extents := extents) (summaries := effects) (options := options) selected

private theorem original_proc :
    (plan graph wordSummaries arities names inputs summaries storage counts operands extents demands w info base options).proc = w.proc := rfl

/-- Every worker plan retains the source procedure at its position
    in the transformed graph. Named lookup selects the same body. -/
theorem run_procedures (ran : run graph root fresh policy options ctx = .ok result) :
    result.procedures.map (·.proc) = result.graph.procs := by
  obtain ⟨⟨called,choices⟩,_,done⟩ := Result.bind_ok ran
  cases done
  dsimp only
  split <;> simp only [prepareBounds,List.map_map,Function.comp_def,original_proc]
  all_goals exact CallBounds.plan_procedures _

theorem run_planned (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) :
    w.toWorker ∈ CallBounds.plan result.graph ∧
    w.elisions.Issued result.graph root (InputPlan.analyze result.graph)
      (EffectPlan.build result.graph (InputPlan.analyze result.graph) ctx) := by
  have data := run_data ran member
  exact ⟨data.member,data.bounds⟩

/-- Every retained tag decision comes from the final graph and this worker's physical code. -/
theorem run_variants (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) :
    w.caseDecisions = if options.variants then Variants.decisions result.graph.records w.proc else #[] :=
  (run_data ran member).tags

theorem run_words (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) : WordPlan result.graph root (wordInputs result.graph root result.effects options) w := by
  rw [run_effects ran]
  exact (run_data ran member).words

theorem run_cursors (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) : CursorPlan result.graph w :=
  (run_data ran member).compaction

/-- Each selected insertion satisfies the hypotheses of the slot guard
    and payload theorems for the very procedure being rendered. -/
theorem run_restore {pc : Nat} {action : SlotRestore.Vacancy}
    (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) (site : w.restores.get[pc]?.join = some action) :
    ∃ width, (SlotRestore.sites w.proc width)[pc]?.join = some action := by
  rw [(run_data ran member).restores] at site
  split at site
  · exact ⟨_,site⟩
  · change (#[] : Array (Option SlotRestore.Vacancy))[pc]?.join = some action at site
    simp at site

theorem run_knownCell {pc : Nat} {answer : ElementCheck.Claim}
    (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) (found : w.knownCells.get[pc]?.join = some answer) :
    (ElementCheck.sites w.proc)[pc]?.join = some answer := by
  rw [(run_data ran member).knownCells] at found
  split at found
  · exact found
  · simp at found

theorem run_fresh (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) :
    w.freshOwners = Initialization.select (Thunk.mk fun _ => result.graph.proceduresByName) w.proc :=
  (run_data ran member).fresh

theorem run_issued (ran : run graph root fresh policy options ctx = .ok result)
    (member : w ∈ result.procedures) :
    w.elisions.Issued result.graph root (InputPlan.analyze result.graph)
      (EffectPlan.build result.graph (InputPlan.analyze result.graph) ctx) :=
  (run_planned ran member).2

end Vive.Core.Optimizer
