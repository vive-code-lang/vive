-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Definition

/-! VC-018. Read back a selected worker in the final C source, under
    both debugging modes. Direct edits on resident items and native
    leaves contribute a helper marked at the declaration. Other
    workers have an instruction stream for every emitted variant. -/
namespace ViveProofs.Diagnostics.Debug.Emission
open Vive.Core Native Definition
open Optimizer.Workers (SelectedFrame)
open Rendering

def wrapped (w : WorkerPlan) (body : String) := if w.proc.decl.nativeLeaf.isSome then w.toEmitter.sourceHelper body else body

theorem larger {e : Emitter} {frame : SelectedFrame e.proc e.storedWords}
    (at_ : Worker.Located e code sites plans frame pc text) (inc : Includes text whole) :
    Worker.Located e code sites plans frame pc whole := by
  obtain ⟨body,merged,idx,stmt,uses,hit,block,cases_⟩ := at_
  refine ⟨body,merged,idx,stmt,uses,hit,block,?_⟩
  intro flags
  obtain ⟨unit,pick_,seen⟩ := cases_ flags
  exact ⟨unit,pick_,inc.displayed seen⟩

/-- The compiler associates each physical line of a helper with its
    declaration, then resets the line table to the synthetic file. -/
def Annotation (info : DebugInfo) (site raw text : String) :=
  ∃ marker, readDirective marker = some (destination info site) ∧
    Includes (String.intercalate "\n" ((raw.splitOn "\n").map (markedLine marker)) ++ "\n" ++ generatedSource) text

theorem helper {e : Emitter} (enabled : e.debugInfo = some info) (seen : Includes (e.sourceHelper raw pc) text) :
    Annotation info (pc.elim e.proc.decl.location (fun i => e.proc.decl.body[i]!.location)) raw text := by
  let site := pc.elim e.proc.decl.location (fun i => e.proc.decl.body[i]!.location)
  refine ⟨e.directive site,resolved e enabled site,?_⟩
  rw [← locateText _ (nonempty e enabled site)]
  simpa [Emitter.sourceHelper,enabled] using seen

/-- Emitted blocks are associated with their input declaration's body
    rows. An invalid coordinate is displayed at the synthetic file. -/
def Indexed (w : WorkerPlan) (frame : SelectedFrame w.proc w.storedWords)
    (rows : Array Line) (info : DebugInfo) (code : List (Instr × Nat)) (sites : List Parallel.Site)
    (plans : List (List Nat)) (text : String) :=
  ∀ {ins pc}, (ins,pc) ∈ code → Blocks.covered sites pc = false →
    let e := variantFrame frame.variant (adjusted w).toEmitter
    readDirective (Blocks.marker e pc) = some (destination info rows[pc]!.location) ∧
      Worker.Located e code sites plans frame pc text

theorem indexed {w : WorkerPlan} {frame : SelectedFrame w.proc w.storedWords}
    (enabled : w.debugInfo = some info) (rendered : Produces (adjusted w) read_ code sites plans frame text) :
    Indexed w frame w.proc.decl.body info code sites plans text := by
  intro ins pc includes outside
  obtain ⟨decl,entry,body,emitted,inc⟩ := rendered
  obtain ⟨ok,here⟩ :=
    Worker.position (e := variantFrame frame.variant (adjusted w).toEmitter) enabled emitted includes outside
  exact ⟨ok,larger here inc⟩

/-- The three actual emission routes for a worker in the debug unit. -/
inductive Output (info : DebugInfo) (w : WorkerPlan) (site : String) (rows : Array Line)
    (read_ : LinearByteFold.ReadTable) (sig : String) (sites : List Parallel.Site) (text : String) : Prop where
  | leaf (foreign_ : w.proc.decl.nativeLeaf.isSome) (raw : String)
      (emit : w.emit read_ sig sites = .ok raw) (displayed : Annotation info site raw text)
  | resident (ordinary_ : w.proc.decl.nativeLeaf = none) (optimized : info.stepping = false)
      (raw : String) (emit : w.toEmitter.residentBody? sig = .ok (some raw)) (displayed : Annotation info site raw text)
  | blocks (ordinary_ : w.proc.decl.nativeLeaf = none) (selected : w.bodies ≠ [])
      (code : List (Instr × Nat)) (plans : List (List Nat)) (reachable : w.proc.reachable = .ok code)
      (cleanup : (adjusted w).toEmitter.cleanups code = .ok plans)
      (variants : ∀ frame ∈ w.bodies, Produces (adjusted w) read_ code sites plans frame text ∧
        Indexed w frame rows info code sites plans text)

theorem output {w : WorkerPlan} (enabled : w.debugInfo = some info) (selected : w.bodies ≠ [])
    (run : w.emit read_ sig sites = .ok raw) (included : Includes (wrapped w raw) text) :
    Output info w w.proc.decl.location w.proc.decl.body read_ sig sites text := by
  by_cases leaf : w.proc.decl.nativeLeaf.isSome
  · simp only [wrapped,if_pos leaf] at included
    exact .leaf leaf raw run (helper enabled included)
  simp only [wrapped,if_neg leaf] at included
  have normal : w.proc.decl.nativeLeaf = none := by simpa using leaf
  rcases Definition.ordinary normal (noChoice (by simp [enabled])) run with ⟨off,body,found,rfl⟩|⟨code,plans,reachable,clean,bodies⟩
  · exact .resident normal (by simpa [enabled] using off) body found (helper enabled included)
  refine .blocks normal selected code plans reachable clean ?_
  intro frame hit
  have prod := (bodies frame hit).larger included
  exact ⟨prod,indexed enabled prod⟩

end ViveProofs.Diagnostics.Debug.Emission
