-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.Partition
import Vive.Compiler.Optimization.Intervals.Program
import Vive.Core.Native.ScalarC.Branches
import Vive.Core.Native.WorkerSelection

/-! Independently check each fixed word comparison in the selected
    ordinary instruction plans. The reader reuses the entry facts
    across workers and the local facts across instructions. -/
namespace Vive.Compiler.Optimization.WordDecisions
open Core Native
open Intervals (Table)

def room (x y : Arg) (r : Intervals.Row) : Bool :=
  (Intervals.bound r x).high.toNat + (Intervals.bound r y).high.toNat < UInt64.size

def fits (rows : Thunk (Option (Option Table))) (extra : Thunk (Option Intervals.Partition.Table)) (pc : Nat) (x y : Arg) :=
  (rows.get.bind (Intervals.atPC · pc)).all (room x y) || Intervals.Partition.test extra.get pc (room x y)

def splitCases (q : CheckedProc) (rows : Thunk (Option (Option Table))) (pc : Nat) (cmp : Cmp) (x y : Arg) (take : Bool) :=
  let extra := Thunk.mk fun _ => Intervals.Partition.solve q x
  (take && cmp == .le && ScalarC.Branches.followsAdd q (fits rows extra) pc x y) ||
    Intervals.Partition.test extra.get pc (fun fs => Intervals.choose fs cmp x y == some take)

def valid (w : Optimizer.Procedure) (rows : Thunk (Option (Option Table)))
    (stored : Thunk (StoredWord.Plan w.proc)) (pc : Nat) (cmp : Cmp) (x y : Arg) (take : Bool) :=
  (x == y && cmp.eval 0 0 == take) ||
  w.storedWords.comparison? pc cmp x y == some take ||
  (rows.get.bind (Intervals.atPC · pc)).all (fun fs => Intervals.choose fs cmp x y == some take) ||
  ScalarC.Branches.decision stored.get pc cmp x y == some take ||
  splitCases w.proc rows pc cmp x y take

structure Decision where
  name : String
  pc : Nat
  verified : Bool

def check (w : Optimizer.Procedure) (rows : Thunk (Option (Option Table)))
    (stored : Thunk (StoredWord.Plan w.proc)) : Instr × Nat → Option Decision
  | (.step (.cmp cmp x y) ..,pc) => do
    let take ← w.wordDecision? pc cmp x y
    return ⟨w.proc.decl.name,pc,valid w rows stored pc cmp x y take⟩
  | _ => none

def bounds (w : Optimizer.Procedure) :=
  Thunk.mk fun _ => w.storedWords.orElse fun _ => StoredWord.analyze w.proc true

def review (l : Lowering) (root : String) (mode : Assumptions) : List Decision :=
  let plan := Optimization.preserved l.graph mode
  let entries := Thunk.mk fun _ => Intervals.Program.inputs l.graph root plan
  l.workerFrames.flatMap fun frame =>
    let rows := Thunk.mk fun _ => Intervals.Program.localTable l.graph root plan frame.proc entries.get
    frame.proc.code.toList.zipIdx.filterMap (check frame.toProcedure rows (bounds frame.toProcedure))

def missing? (checks : List Decision) := checks.find? (!·.verified)

def inspect (l : Lowering) (root : String) (mode : Assumptions) : Except Decision Nat :=
  let checks := review l root mode
  match missing? checks with
  | none => .ok checks.length
  | some at_ => .error at_

def certify (l : Lowering) (root : String) : Except Decision (Nat × Assumptions) :=
  match inspect l root .unrestricted with
  | .ok n => .ok (n,.unrestricted)
  | .error _ => (inspect l root .byValue).map (·,.byValue)

theorem certified (success : certify l root = .ok (n,mode)) : inspect l root mode = .ok n := by
  unfold certify at success
  split at success
  · cases success; assumption
  cases hit : inspect l root .byValue <;> rw [hit] at success
  · contradiction
  · cases success; exact hit

def rows (l : Lowering) (root : String) (mode : Assumptions) (w : Optimizer.Procedure) :=
  Thunk.mk fun _ => Intervals.Program.localTable l.graph root (Optimization.preserved l.graph mode) w.proc

theorem site (w : Optimizer.Workers.Frame) (frame : w ∈ l.workerFrames)
    (at_ : w.proc.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (fixed : w.toProcedure.wordDecision? pc cmp x y = some take) :
    ⟨w.proc.decl.name,pc,valid w.toProcedure (rows l root mode w.toProcedure) (bounds w.toProcedure) pc cmp x y take⟩
      ∈ review l root mode := by
  apply List.mem_flatMap.mpr
  refine ⟨w,frame,List.mem_filterMap.mpr ⟨(.step (.cmp cmp x y) yes no,pc),?_,?_⟩⟩
  · apply List.mem_zipIdx_iff_getElem?.mpr
    simpa using at_
  · simp only [check,fixed,bind,Option.bind,pure,Pure.pure]
    rfl

theorem verified {w : Optimizer.Procedure} (ok : inspect l root mode = .ok n)
    (member : ∃ frame ∈ l.workerFrames, w = frame.toProcedure)
    (at_ : w.proc.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (fixed : w.wordDecision? pc cmp x y = some take) :
    valid w (rows l root mode w) (bounds w) pc cmp x y take := by
  simp only [inspect] at ok
  split at ok <;> try contradiction
  rename_i success
  obtain ⟨frame,found,rfl⟩ := member
  have h := List.find?_eq_none.mp success _ (site (root := root) (mode := mode) frame found at_ fixed)
  simpa using h

theorem selected {l : Lowering} {w : WorkerPlan} (worker : w ∈ (l.planWorkers reader_ kernels).workers) :
    ∃ frame ∈ l.workerFrames, (variantFrame variant w.toEmitter).toProcedure = frame.toProcedure := by
  obtain ⟨chosen,member,rfl⟩ := List.mem_map.mp worker
  exact Optimizer.Workers.select_member member

end Vive.Compiler.Optimization.WordDecisions
