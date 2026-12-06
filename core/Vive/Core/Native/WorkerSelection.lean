-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.Target
import Vive.Core.Optimize.ArithmeticRegion.Plan

namespace Vive.Core.Native

open Optimizer.Workers (WorkerVariant SelectedFrame)

def variantFrame (v : WorkerVariant) (e : Emitter) : Emitter :=
  let supplied : SlotIndex (v.inputs e.toFrame) :=
    match v with
    | .checked => ⟨_,rfl⟩
    | .ordinary | .range | .full | .finite => e.supplied
  {e with valueInputs := v.inputs e.toFrame, supplied}

structure WorkerPlan extends Emitter where
  bodies : List (SelectedFrame proc storedWords)
  arithmetic : Optimizer.ArithmeticRegion.Assessment

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

structure SelectedWorkers where
  read : LinearByteFold.ReadTable
  workers : List WorkerPlan
  fpEnvironment : Bool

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
  ⟨read,workers,l.fpEnvironment⟩

def WorkerPlan.loopSelections (w : WorkerPlan) (goal : Loops.Goal) :=
  (⟨w.toFrame,w.bodies⟩ : Optimizer.Workers.WorkerPlan).loopSelections goal

end Vive.Core.Native
