-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.History
import ViveProofs.Diagnostics.FlowIssues.Entry
import ViveProofs.Cost.Admission

/-! Recover the real first failing visit from the terminating admission worklist. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check Check.Flow
open Vive.Analysis.Worklist (Run)

abbrev config (p : Program) (d : Proc) (code : Array Instr) (quiet : Std.HashSet String)
    (plan : CallFrame.Plan) (materialize : Bool) := setup p d code d.slots.toArray quiet plan materialize

abbrev captureAt (d : Proc) (code : Array Instr) := capture d.args.length code (conditions d)

variable (p : Program) (d : Proc) (code : Array Instr) (quiet : Std.HashSet String)
  (plan : CallFrame.Plan) (summary : Summary α) (materialize : Bool)

structure Failure (msg : String) where
  entry : Live
  loaded : d.slots.toArray.mapM (entrySlot d) = .ok entry
  first : First (config p d code quiet plan materialize) summary entry msg
  inside : first.issue.input.1 < code.size

def Rejected (msg : String) := Nonempty (Invalid d msg) ∨ Nonempty (Failure p d code quiet plan summary materialize msg)

abbrev Failed (msg : String) := Rejected p d code quiet plan (captureAt d code) false msg

theorem walk_iff (graph : ControlFlow.Graph code) :
    walkStates p d code quiet plan summary materialize = .error msg ↔
      Rejected p d code quiet plan summary materialize msg := by
  let c := config p d code quiet plan materialize
  constructor
  · intro fail
    have run := Cost.Admission.resolved p d code quiet plan summary materialize graph.entry
      (fun i h => (graph.get i h).successors)
    unfold Cost.Admission.Accounted Cost.Admission.Bounded at run
    rw [fail] at run
    cases loaded : d.slots.toArray.mapM (entrySlot d) with
    | error why =>
      simp only [loaded,Except.error.injEq] at run
      rw [run]
      exact .inl ((entry_iff d).mp loaded)
    | ok entry =>
      rw [loaded] at run
      obtain ⟨history,checked,_⟩ := run
      obtain ⟨first⟩ := First.ofRun checked
      have valid := Cost.Admission.visited graph loaded first.run first.issue (by simp)
      exact .inr ⟨⟨entry,loaded,first,valid⟩⟩
  rintro (bad|failure)
  · simp only [walkStates,dispatch_eq]
    rw [(entry_iff d).mpr bad]
    rfl
  obtain ⟨f⟩ := failure
  simp only [walkStates,dispatch_eq]
  rw [f.loaded]
  exact f.first.run.result

/-- The real flow result rejects exactly when setup has a malformed
    live loan or the finite worklist encounters the first failed visit. -/
theorem flow_iff (graph : ControlFlow.Graph code) : Check.flow p d code quiet plan = .error msg ↔
    Failed p d code quiet plan msg := by
  rw [Failed,←walk_iff p d code quiet plan _ _ graph]
  unfold Check.flow captureAt
  dsimp only
  cases walkStates p d code quiet plan (capture d.args.length code (conditions d)) false <;>
    simp [bind,Except.bind,pure,Except.pure]

theorem states_iff (graph : ControlFlow.Graph code) : Check.flowStates p d code quiet plan = .error msg ↔
    Rejected p d code quiet plan (fun _ _ _ _ => ()) true msg := by
  rw [←walk_iff p d code quiet plan _ _ graph]
  unfold Check.flowStates
  cases walkStates p d code quiet plan (fun _ _ _ _ => ()) true <;> simp [bind,Except.bind,pure,Except.pure]

variable {p d code quiet plan summary materialize}

def Failure.pc (f : Failure p d code quiet plan summary materialize msg) := f.first.issue.input.1

theorem Failure.row (f : Failure p d code quiet plan summary materialize msg) (size : code.size = d.body.size) :
    ∃ row ins, d.body[f.pc]? = some row ∧ code[f.pc]? = some ins ∧
      msg = s!"{row.location}: {f.first.cause.text d} ({d.sourceName}/{label d f.pc}: {String.intercalate " " row.words})" := by
  have left : f.pc < code.size := f.inside
  have right : f.pc < d.body.size := size ▸ left
  refine ⟨_,_,getElem?_pos d.body f.pc right,getElem?_pos code f.pc left,?_⟩
  have shown : msg = display d f.pc f.first.cause := f.first.shown
  simpa [display,render,getElem!_pos d.body f.pc right] using shown

end ViveProofs.Diagnostics.FlowIssues
