-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.Target
import Vive.Core.Optimize.ArithmeticRegion.Plan

namespace Vive.Core.Native

open Optimizer.Workers (WorkerVariant SelectedFrame)

def variantFrame (v : WorkerVariant) (e : Emitter) : Emitter :=
  let inputs := v.inputs e.toFrame
  let supplied : SlotIndex inputs :=
    if checked : v == .checked then ⟨_,rfl⟩
    else cast (congrArg SlotIndex (if_neg checked).symm) e.supplied
  {e with valueInputs := inputs, supplied}

structure WorkerPlan extends Emitter where
  bodies : List (SelectedFrame proc storedWords)
  arithmetic : Optimizer.ArithmeticRegion.Assessment

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

structure SelectedWorkers where
  read : LinearByteFold.ReadTable
  workers : List WorkerPlan
  fpEnvironment : Bool
  protectedWorkers : List WorkerPlan := []

/-- Materialize the optimizer's selected frames in this translation unit. -/
def Lowering.planWorkers (l : Lowering) (tableWords : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : SelectedWorkers :=
  let read := LinearByteFold.reader l.graph tableWords
  let plans := Optimizer.Workers.select l.graph l.effects l.workerFrames read prepared
  let context := Optimizer.ArithmeticRegion.Context.ofProcs? l.graph.procs
  let workers := plans.map fun plan =>
    let frame := l.emitter plan.toFrame
    let arithmetic := Optimizer.ArithmeticRegion.assess frame.proc context l.effects frame.loopLowering
      (!frame.banked && frame.placeResults.isEmpty && !frame.faulty.contains frame.proc.decl.name) l.admittedByteLoans
      (fun _ => frame.loops.facts.filterMap fun f => if f.guards.isEmpty then f.trip else none)
    WorkerPlan.mk frame plan.bodies arithmetic
  let extra := l.controls.elim [] fun c =>
    if c.shared.isEmpty then [] else workers.filterMap fun w =>
      if c.shared.contains w.proc.decl.name then
        some {w with localSymbols := l.protectedNames, fpEnvironment := true, admittedFP := l.admittedFP}
      else none
  ⟨read,workers,l.fpEnvironment,extra⟩

def WorkerPlan.loopSelections (w : WorkerPlan) (goal : Loops.Goal) :=
  (⟨w.toFrame,w.bodies⟩ : Optimizer.Workers.WorkerPlan).loopSelections goal

end Vive.Core.Native
