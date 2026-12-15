-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Pipeline

/-! Relate worker decisions to the facts derived from the final graph. -/
namespace Vive.Core.Optimizer

theorem run_effects (ran : run graph root fresh policy options ctx = .ok result) :
    result.effects = EffectPlan.build result.graph (InputPlan.analyze result.graph) ctx := by
  obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok ran
  cases done
  rfl

def WordPlan (graph : Checked) (root : String) (inputs : Loops.Inputs) (w : Procedure) :=
  let demand := BitDemand.program graph root inputs.arguments
  let basis := queried w.proc inputs w.bitDemand (demand.contains w.proc.decl.name || (Loops.discover w.proc).regions.isEmpty && !argumentTest w.proc inputs)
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

private theorem worker_properties (member : w ∈ CallBounds.plan graph) :
    let inputs := InputPlan.analyze graph
    let effects := EffectPlan.build graph inputs ctx
    let workers := Planning.workers graph inputs options
    let facts := Planning.context graph root inputs effects workers options policy choices
    PlanFacts graph root inputs effects options
      (facts.plan ⟨w, base⟩) := by
  refine { member, bounds := ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩, tags := ?_, words := ?_,
           compaction := ⟨?_,rfl⟩, restores := rfl, knownCells := rfl, fresh := rfl }
  · change (if options.variants then Variants.decisions graph.records else fun _ => #[]) w.proc = _
    split <;> rfl
  · -- Reduce the fields before comparing the two folds over loop tests.
    simp only [WordPlan,Planning.Context.plan,Id.run,pure,Pure.pure,Planning.context,wordInputs,CallBounds.topology member,and_self]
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
  obtain ⟨_,fromBase,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,selected,rfl⟩ := List.mem_map.mp fromBase
  exact worker_properties (root := root) (ctx := ctx) (options := options) (policy := policy) (choices := choices) selected

private theorem original_proc (ctx : Planning.Context graph inputs) (w : Planning.Worker graph inputs) :
    (ctx.plan w).proc = w.proc := rfl

theorem runWorker?_eq (graph : Checked) (root name : String) (policy : Loops.PolicyFile)
    (options : Options) (ctx : EffectContext) :
    runWorker? graph root name policy options ctx =
      (run graph root true policy options ctx).map (fun p => p.procedures.find? (·.proc.decl.name == name)) := by
  unfold runWorker? run
  cases throughCalls graph root true options ctx with
  | error e => rfl
  | ok stage =>
    simp only [bind,Except.bind,pure,Except.pure,Except.map,List.find?_map,Function.comp_def,original_proc]

/-- Every worker plan retains the source procedure at its position
    in the transformed graph. Named lookup selects the same body. -/
theorem run_procedures (ran : run graph root fresh policy options ctx = .ok result) :
    result.procedures.map (·.proc) = result.graph.procs := by
  obtain ⟨⟨called,choices⟩,_,done⟩ := Result.bind_ok ran
  cases done
  dsimp only
  simp only [Planning.prepare,Planning.workers,List.map_map,Function.comp_def,original_proc]
  exact CallBounds.plan_procedures _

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
