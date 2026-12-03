-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Definition
import ViveProofs.Diagnostics.Debug.Optimization
import Vive.Core.Native.Lowering
import Vive.Core.Requirements.Closure

/-! VC-018. Locate the actual emitted variant text in the worker
    definitions returned to the translation-unit writer. -/
namespace ViveProofs.Diagnostics.Debug.Unit
open Vive.Core Native Definition
open Optimizer.Workers (SelectedFrame)
open Rendering

private theorem prototype (mem : w ∈ workers) :
    ∃ sig, (w,sig) ∈ workerPrototypes workers inlineRoot := by
  unfold workerPrototypes
  refine ⟨_,List.mem_map.mpr ⟨w,mem,rfl⟩⟩

theorem definition {w : WorkerPlan} {plan : SelectedWorkers} (member : w ∈ plan.workers)
    (ordinary : w.proc.decl.nativeLeaf = none)
    (made : WorkerBody.render plan root scans wrappers = .ok outputs) :
    ∃ sig sites body text, (w,sig) ∈ workerPrototypes plan.workers root ∧
      (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      w.emit plan.read sig sites = .ok body ∧ text ∈ outputs ∧ Includes body text := by
  rcases plan with ⟨read_,workers⟩
  unfold WorkerBody.render at made
  obtain ⟨defs,emitted,made⟩ := Result.bind_ok made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  cases Except.ok.inj made
  obtain ⟨sig,used⟩ := prototype (inlineRoot := root) member
  obtain ⟨text,part,run⟩ := Requirements.mapM_member emitted used
  obtain ⟨sites,placed,run⟩ := Result.bind_ok run
  obtain ⟨body,code,run⟩ := Result.bind_ok run
  refine ⟨sig,sites,body,text,used,placed,code,?_,?_⟩
  · simp [part]
  simp only [ordinary,Option.isSome_none,Bool.false_eq_true,ite_false,pure_bind] at run
  split at run
  all_goals
    split at run
    · cases Except.ok.inj run
      exact Includes.refl _
    · obtain ⟨helpers,_,eq⟩ := Result.bind_ok run
      cases Except.ok.inj eq
      exact joined (by simp) _

/-- Each selected variant's actual dispatchable body is present in
    the emitted function definitions, including any wrappers. -/
theorem produced {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords} {plan : SelectedWorkers}
    (member : w ∈ plan.workers) (belongs : frame ∈ w.bodies)
    (ordinary : w.proc.decl.nativeLeaf = none) (stepping : w.debugInfo.any (·.stepping) = true)
    (made : WorkerBody.render plan root scans wrappers = .ok outputs) :
    ∃ sites code plans, (Parallel.gates w.proc).mapM (Parallel.site w.proc) = .ok sites ∧
      w.proc.reachable = .ok code ∧ (adjusted w).toEmitter.cleanups code = .ok plans ∧
      ∃ text ∈ outputs, Produces (adjusted w) plan.read code sites plans frame text := by
  obtain ⟨_,sites,body,text,_,placed,emit,mem,inc⟩ := definition member ordinary made
  obtain ⟨code,plans,ran,clean,build⟩ := worker ordinary stepping emit belongs
  exact ⟨sites,code,plans,placed,ran,clean,text,mem,build.larger inc⟩

theorem larger {e : Emitter} {frame : SelectedFrame e.proc e.storedWords}
    (at_ : Worker.Located e code sites plans frame pc text) (inc : Includes text whole) :
    Worker.Located e code sites plans frame pc whole := by
  obtain ⟨body,merged,idx,stmt,uses,hit,block,cases_⟩ := at_
  refine ⟨body,merged,idx,stmt,uses,hit,block,?_⟩
  intro flags
  obtain ⟨unit,pick_,seen⟩ := cases_ flags
  exact ⟨unit,pick_,inc.displayed seen⟩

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

/-- Every selected variant of an ordinary worker contributes a source
    marker and its actual compiled block to the final stepping-mode
    translation unit, for each retained PC outside a parallel region. -/
theorem translation {l : Lowering} {tables : PreparedTables} {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords}
    (made : l.render root tables prepared wrappers = .ok unit)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared).workers)
    (belongs : frame ∈ w.bodies) (ordinary : w.proc.decl.nativeLeaf = none)
    (enabled : l.debugInfo = some info) (step : info.stepping) :
    Recorded w frame w.proc.decl info unit.render := by
  unfold Lowering.render at made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  obtain ⟨defs,rendered,made⟩ := Result.bind_ok made
  cases Except.ok.inj made
  have marks := (hasDebug member).trans enabled
  obtain ⟨sites,code,plans,regions,ran,clean,text,mem,prod⟩ :=
    produced member belongs ordinary (by simp [marks,step]) rendered
  refine ⟨sites,code,plans,regions,ran,clean,?_⟩
  intro ins pc included outside line path n found loc pos
  obtain ⟨decl,entry,body,emitted,inc⟩ := prod
  obtain ⟨ok,here⟩ :=
    Worker.emission (e := variantFrame frame.variant (adjusted w).toEmitter) marks emitted found loc pos included outside
  exact ⟨ok,larger here (inc.trans ((joined (List.mem_append_right _ mem) _).after _))⟩

/-- Under preparation and stepping-mode rendering, read every emitted
    location against the original declaration before optimizer passes. -/
theorem prepared {l : Lowering} {tables : PreparedTables} {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords}
    (prep : Lowering.prepare g entry stem watch fresh loans layout inputs policy opts separate imports abi = .ok l)
    (made : l.render root tables prepared_ wrappers = .ok unit)
    (member : w ∈ (l.planWorkers (tables.words l.graph) prepared_).workers)
    (belongs : frame ∈ w.bodies) (ordinary : w.proc.decl.nativeLeaf = none)
    (enabled : opts.debugInfo = some info) (step : info.stepping) :
    ∃ p ∈ g.procs, w.proc.decl = {p.decl with name := w.proc.decl.name} ∧
      Recorded w frame p.decl info unit.render := by
  obtain ⟨p,mem,same⟩ := Optimization.source prep member
  refine ⟨p,mem,same,?_⟩
  have got := translation made member belongs ordinary (Optimization.debugInfo prep enabled) step
  rw [same] at got
  exact got

end ViveProofs.Diagnostics.Debug.Unit
