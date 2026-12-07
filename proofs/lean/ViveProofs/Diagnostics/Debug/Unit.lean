-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Emission
import ViveProofs.Renderer.Procedures
import ViveProofs.Diagnostics.Debug.Optimization
import ViveProofs.Exports.Emission
import Vive.Core.Requirements.Closure

/-! VC-018. Locate the actual emitted variant text in the worker
    definitions returned to the translation-unit writer. -/
namespace ViveProofs.Diagnostics.Debug.Unit
open Vive.Core Native Definition
open Optimizer.Workers (SelectedFrame)
open Rendering Emission

private theorem prototype (mem : w ∈ workers) :
    ∃ sig, (w,sig) ∈ workerPrototypes workers inlineRoot := by
  unfold workerPrototypes
  refine ⟨_,List.mem_map.mpr ⟨w,mem,rfl⟩⟩

theorem envelope {w : WorkerPlan} {plan : SelectedWorkers} (member : w ∈ plan.workers)
    (made : WorkerBody.render plan root scans wrappers = .ok outputs) :
    ∃ addresses sig sites body text, (w,sig) ∈ workerPrototypes plan.workers root ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      (w.debugInfo.isSome → addresses = w.literalBytes) ∧
      ({w with literalBytes := addresses} : WorkerPlan).emit plan.read sig sites = .ok body ∧
      text ∈ outputs ∧ Includes (wrapped w body) text := by
  rcases plan with ⟨read_,workers⟩
  unfold WorkerBody.render at made
  obtain ⟨tables,_,made⟩ := Result.bind_ok made
  obtain ⟨defs,emitted,made⟩ := Result.bind_ok made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  cases Except.ok.inj made
  obtain ⟨sig,used⟩ := prototype (inlineRoot := root) member
  obtain ⟨text,part,run⟩ := Requirements.mapM_member emitted (List.mem_append_left [] used)
  obtain ⟨sites,placed,run⟩ := Result.bind_ok run
  obtain ⟨body,code,run⟩ := Result.bind_ok run
  refine ⟨_,sig,sites,body,text,used,placed,?_,code,?_,?_⟩
  · intro debug
    simp [debug]
  · simp [part]
  unfold wrapped
  dsimp only at run
  generalize (if w.proc.decl.nativeLeaf.isSome then w.toEmitter.sourceHelper body else body) = marked at run ⊢
  repeat' first
    | solve | cases Except.ok.inj run; exact Includes.refl _
    | solve | cases Except.ok.inj run; exact ((Includes.refl _).before _).after _
    | solve | obtain ⟨helpers,_,eq⟩ := Result.bind_ok run; cases Except.ok.inj eq; exact joined (by simp) _
    | split at run
    | simp only [pure_bind] at run

theorem definition {w : WorkerPlan} {plan : SelectedWorkers} (member : w ∈ plan.workers)
    (ordinary : w.proc.decl.nativeLeaf = none)
    (made : WorkerBody.render plan root scans wrappers = .ok outputs) :
    ∃ addresses sig sites body text, (w,sig) ∈ workerPrototypes plan.workers root ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      ({w with literalBytes := addresses} : WorkerPlan).emit plan.read sig sites = .ok body ∧
      text ∈ outputs ∧ Includes body text := by
  obtain ⟨addresses,sig,sites,body,text,used,placed,_,code,mem,inc⟩ := envelope member made
  exact ⟨addresses,sig,sites,body,text,used,placed,code,mem,by simpa [wrapped,ordinary] using inc⟩

/-- Each selected variant's actual dispatchable body is present in
    the emitted function definitions, including any wrappers. -/
theorem produced {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords} {plan : SelectedWorkers}
    (member : w ∈ plan.workers) (belongs : frame ∈ w.bodies)
    (ordinary : w.proc.decl.nativeLeaf = none) (stepping : w.debugInfo.any (·.stepping) = true)
    (made : WorkerBody.render plan root scans wrappers = .ok outputs) :
    ∃ sites code plans, (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      w.proc.reachable = .ok code ∧ (adjusted w).toEmitter.cleanups code = .ok plans ∧
      ∃ text ∈ outputs, Produces (adjusted w) plan.read code sites plans frame text := by
  obtain ⟨addresses,_,sites,body,text,_,placed,same,emit,mem,inc⟩ := envelope member made
  rw [same (by cases h : w.debugInfo <;> simp_all)] at emit
  simp only [wrapped,ordinary,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at inc
  obtain ⟨code,plans,ran,clean,build⟩ := worker ordinary stepping emit belongs
  exact ⟨sites,code,plans,placed,ran,clean,text,mem,build.larger inc⟩

theorem larger {e : Emitter} {frame : SelectedFrame e.proc e.storedWords}
    (at_ : Worker.Located e code sites plans frame pc text) (inc : Includes text whole) :
    Worker.Located e code sites plans frame pc whole := Emission.larger at_ inc

private theorem hasDebug {l : Lowering} (member : w ∈ (l.planWorkers read_ prepared).workers) :
    w.debugInfo = l.debugInfo := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  rfl

/-- Output locations indexed by the body array of the named source
    declaration and the compiler’s actual retained PC stream. -/
def Recorded (w : WorkerPlan) (frame : SelectedFrame w.proc w.storedWords)
    (source : Proc) (info : DebugInfo) (text : String) :=
  ∃ sites code plans, (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
    w.proc.reachable = .ok code ∧ (adjusted w).toEmitter.cleanups code = .ok plans ∧
    ∀ {ins pc}, (ins,pc) ∈ code → Blocks.covered sites pc = false →
    ∀ {line path} {n : Nat}, source.body[pc]? = some line → line.location = s!"{path}:{n}" → n > 0 →
      let e := variantFrame frame.variant (adjusted w).toEmitter
      readDirective (Blocks.marker e pc) = some (info.sourcePath path,n) ∧
        Worker.Located e code sites plans frame pc text

theorem emitted {unit : Vive.C.TranslationUnit} {l : Lowering} {tables : PreparedTables} {w : WorkerPlan}
    (rendered : l.definitions root tables prepared wrappers = .ok unit.definitions)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared).workers) (enabled : l.debugInfo = some info) :
    let plan := l.planWorkers (tables.words l.graph) prepared
    ∃ sig sites, (w,sig) ∈ workerPrototypes plan.workers root ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      Emission.Output info w w.proc.decl.location w.proc.decl.body plan.read sig sites unit.render := by
  obtain ⟨addresses,sig,sites,raw,text,name,regions,same,run,mem,visible⟩ := envelope member rendered
  rw [same (by simp [(hasDebug member).trans enabled])] at run
  refine ⟨sig,sites,name,regions,?_⟩
  have include_ : Includes text unit.render := (joined (List.mem_append_right _ mem) _).after _
  exact Emission.output ((hasDebug member).trans enabled) (Renderer.Selection.available member) run (visible.trans include_)

theorem final {l : Lowering} {tables : PreparedTables} {w : WorkerPlan}
    (made : l.render root tables prepared wrappers = .ok unit)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared).workers) (enabled : l.debugInfo = some info) :
    let plan := l.planWorkers (tables.words l.graph) prepared
    ∃ sig sites, (w,sig) ∈ workerPrototypes plan.workers root ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      Emission.Output info w w.proc.decl.location w.proc.decl.body plan.read sig sites unit.render := by
  exact emitted (Exports.rendered_defs l made) member enabled

def Compiled (g : Checked) (info : DebugInfo) (plan : SelectedWorkers) (root : Option InlineRoot)
    (w : WorkerPlan) (text : String) :=
  ∃ p ∈ g.procs, w.proc.decl = {p.decl with name := w.proc.decl.name} ∧
    ∃ sig sites, (w,sig) ∈ workerPrototypes plan.workers root ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      Emission.Output info w p.decl.location p.decl.body plan.read sig sites text

/-- For every selected worker with debug information, recover its exact
    input declaration (up to its private symbol). The emitted unit has
    either the declaration marker for a helper, or the instruction
    markers and actual blocks for every selected variant. -/
theorem compiled {l : Lowering} {tables : PreparedTables} {w : WorkerPlan}
    (prep : Lowering.prepare g entry stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (made : l.render root tables prepared wrappers = .ok unit)
    (enabled : opts.debugInfo = some info)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared).workers) :
    Compiled g info (l.planWorkers (tables.words l.graph) prepared) root w unit.render := by
  obtain ⟨src,original,decl⟩ := Optimization.source prep member
  obtain ⟨sig,sites,name,regions,route⟩ := final made member (Optimization.debugInfo prep enabled)
  refine ⟨src,original,decl,sig,sites,name,regions,?_⟩
  rw [decl] at route
  exact route

/-- Every procedure of the optimized graph contributes one of the
    three production forms to the final unit. -/
theorem procedure {l : Lowering} {tables : PreparedTables} {q : CheckedProc}
    (prep : Lowering.prepare g entry stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (made : l.render root tables prepared wrappers = .ok unit)
    (enabled : opts.debugInfo = some info)
    (member : q ∈ l.graph.procs) :
    let plan := l.planWorkers (tables.words l.graph) prepared
    ∃ w ∈ plan.workers, w.proc = q ∧ Compiled g info plan root w unit.render := by
  obtain ⟨w,mem,rfl,_⟩ := Renderer.Selection.covered prep member
  exact ⟨w,mem,rfl,compiled prep made enabled mem⟩

theorem records {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords} {src : Proc}
    (regions : (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites)
    (route : Emission.Output info w src.location src.body table sig sites text)
    (member : frame ∈ w.bodies) (ordinary : w.proc.decl.nativeLeaf = none) (step : info.stepping) :
    Recorded w frame src info text := by
  cases route with
  | leaf foreign_ => simp [ordinary] at foreign_
  | resident _ off => simp [step] at off
  | blocks _ _ code plans ran clean all =>
    refine ⟨sites,code,plans,regions,ran,clean,?_⟩
    intro ins pc hit outside line path n recorded loc pos
    have sites_ := (all frame member).2 hit outside
    obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp recorded
    rwa [getElem!_pos src.body pc inside,loc,destination_source info path pos] at sites_

/-- Every selected variant of an ordinary worker contributes a source
    marker and its actual compiled block to the final stepping-mode
    translation unit, for each retained PC outside a parallel region. -/
theorem translation {l : Lowering} {tables : PreparedTables} {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords}
    (made : l.render root tables prepared wrappers = .ok unit)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared).workers)
    (belongs : frame ∈ w.bodies) (ordinary : w.proc.decl.nativeLeaf = none)
    (enabled : l.debugInfo = some info) (step : info.stepping) :
    Recorded w frame w.proc.decl info unit.render := by
  obtain ⟨_,_,_,regions,route⟩ := final made member enabled
  exact records regions route belongs ordinary step

/-- Under preparation and stepping-mode rendering, read every emitted
    location against the original declaration before optimizer passes. -/
theorem prepared {l : Lowering} {tables : PreparedTables} {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords}
    (prep : Lowering.prepare g entry stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (made : l.render root tables prepared_ wrappers = .ok unit)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared_).workers)
    (belongs : frame ∈ w.bodies) (ordinary : w.proc.decl.nativeLeaf = none)
    (enabled : opts.debugInfo = some info) (step : info.stepping) :
    ∃ p ∈ g.procs, w.proc.decl = {p.decl with name := w.proc.decl.name} ∧
      Recorded w frame p.decl info unit.render := by
  obtain ⟨p,mem,same,_,_,_,regions,route⟩ := compiled prep made enabled member
  exact ⟨p,mem,same,records regions route belongs ordinary step⟩

end ViveProofs.Diagnostics.Debug.Unit
