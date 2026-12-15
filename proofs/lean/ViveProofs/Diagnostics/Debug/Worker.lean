-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.WorkerBody
import ViveProofs.Diagnostics.Debug.Blocks
import ViveProofs.Diagnostics.Debug.Directive
import ViveProofs.Diagnostics.Debug.Multiline

/-! VC-018. In a native function emitted with debug information, the
    selected alternative of every retained PC occurs with a directive
    that names the local file and source row recorded by that PC. -/
namespace ViveProofs.Diagnostics.Debug.Worker
open Vive.Core Native
open Optimizer.Workers (SelectedFrame)
open Blocks Rendering
open Vive.C (Statement)

/-- The full label table seen by the native function writer. -/
def lines (e : Emitter) (prelude blocks exits : List Statement) :=
  let mark := e.directive e.proc.decl.location
  prelude.map (.located mark ·) ++ blocks ++ exits.map (.located mark ·)

theorem function {e : Emitter} (enabled : e.debugInfo = some info) (mem : stmt ∈ blocks)
    (picked : pick flags stmt = .located mark unit) :
    Displayed (Statement.targets (lines e prelude blocks exits)) mark unit
      (e.sourceFunction declaration prelude blocks exits) := by
  have seen := rendered (lines e prelude blocks exits) (by simp [lines,mem]) picked
  simp only [Emitter.sourceFunction,enabled,Option.isNone_some,Bool.false_eq_true,ite_false]
  exact ((((seen.prepend _).append _).append _).append _).append _

private theorem invariant {α σ : Type} (p : σ → Prop) {xs : List α} {first last : σ}
    {advance : α → σ → Result (ForInStep σ)} (run : forIn xs first advance = .ok last)
    (initial : p first) (step : ∀ item start next, p start → advance item start = .ok next → p next.value) :
    p last := by
  induction xs generalizing first with
  | nil => cases run; exact initial
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨b,checked,more⟩ := Result.bind_ok run
    have keep := step x first b initial checked
    cases b with
    | done => cases more; exact keep
    | yield => exact ih more keep

variable {e : Emitter} {frame : SelectedFrame e.proc e.storedWords}

/-- The merged target alternatives are aligned on the PCs in code
    order that are external to compiled parallel regions. -/
theorem merged (enabled : e.debugInfo = some info)
    (out : e.mergedCode code sites plans frame = .ok body) :
    Positions e (indices sites code) body.blocks := by
  unfold Emitter.mergedCode at out
  have same : e.wordStorage = e.lowWords := by simp [Emitter.wordStorage,enabled,Id.run]
  rw [same] at out
  cases targets : frame.targets with
  | nil => rw [targets] at out; cases out
  | cons t ts =>
    obtain ⟨goal,selected⟩ := t
    simp only [targets,pure_bind,enabled,Option.isSome_some,Bool.true_or,ite_true] at out
    obtain ⟨start,ready,out⟩ := Result.bind_ok out
    obtain ⟨final,merge,out⟩ := Result.bind_ok out
    cases Except.ok.inj out
    apply invariant (fun (w : WorkerCode) => Positions e (indices sites code) w.blocks) merge (placed enabled ready)
    intro item current next old step
    obtain ⟨target,other⟩ := item
    dsimp only at step
    split at step
    · obtain ⟨w,read_,step⟩ := Result.bind_ok step
      cases Except.ok.inj step
      exact under (placed enabled read_) old
    · cases Except.ok.inj step
      exact old

theorem assembled (out : e.emitBody table code sites plans frame declaration entry = .ok text) :
    ∃ prelude body aux exits, e.mergedCode code sites plans frame = .ok body ∧
      text = e.sourceFunction declaration prelude (body.blocks ++ aux) exits := by
  unfold Emitter.emitBody at out
  obtain ⟨body,assembled,out⟩ := Result.bind_ok out
  obtain ⟨exits,_,out⟩ := Result.bind_ok out
  obtain ⟨_,_,out⟩ := Result.bind_ok out
  cases Except.ok.inj out
  exact ⟨_,_,_,_,assembled,rfl⟩

/-- A selected PC and its compiled block share an index in the
    instruction and statement streams. Each target choice's full
    statement occurs immediately after the PC's marker in the text. -/
def Located (e : Emitter) (code : List (Instr × Nat)) (sites : List Parallel.Site)
    (plans : List (List Nat)) (frame : SelectedFrame e.proc e.storedWords) (pc : Nat) (text : String) :=
  ∃ body, e.mergedCode code sites plans frame = .ok body ∧ ∃ (idx : Nat) (stmt : Statement) (uses : Statement.Targets),
    (indices sites code)[idx]? = some pc ∧ body.blocks[idx]? = some stmt ∧ ∀ flags, ∃ unit,
      pick flags stmt = .located (marker e pc) unit ∧ Displayed uses (marker e pc) unit text

theorem position (enabled : e.debugInfo = some info)
    (out : e.emitBody table code sites plans frame declaration entry = .ok text)
    (included : (ins,pc) ∈ code) (external_ : covered sites pc = false) :
    readDirective (marker e pc) = some (destination info e.proc.decl.body[pc]!.location) ∧
      Located e code sites plans frame pc text := by
  refine ⟨resolved e enabled _,?_⟩
  obtain ⟨prelude,body,aux,exits,compile,rfl⟩ := assembled out
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp (member included external_)
  obtain ⟨stmt,hit,all⟩ := (merged enabled compile).lookup idx
  refine ⟨body,compile,i,stmt,Statement.targets (lines e prelude (body.blocks ++ aux) exits),idx,hit,?_⟩
  intro flags
  obtain ⟨unit,sel⟩ := all flags
  exact ⟨unit,sel,function enabled (List.mem_append_left _ (List.mem_of_getElem? hit)) sel⟩

theorem emission (enabled : e.debugInfo = some info)
    (out : e.emitBody table code sites plans frame declaration entry = .ok text)
    (recorded : e.proc.decl.body[pc]? = some line) (loc : line.location = s!"{path}:{n}") (pos : n > 0)
    (included : (ins,pc) ∈ code) (external_ : covered sites pc = false) :
    readDirective (marker e pc) = some (info.sourcePath path,n) ∧ Located e code sites plans frame pc text := by
  have record := position enabled out included external_
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp recorded
  rwa [getElem!_pos e.proc.decl.body pc inside,loc,destination_source info path pos] at record

end ViveProofs.Diagnostics.Debug.Worker
