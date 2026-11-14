-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.Target

namespace Vive.Core.Native

open Optimizer.Workers (WorkerVariant SelectedFrame)

def variantFrame (v : WorkerVariant) (e : Emitter) : Emitter :=
  {e with valueInputs := v.inputs e.toFrame}

structure WorkerPlan extends Emitter where
  bodies : List (SelectedFrame proc storedWords)

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

structure SelectedWorkers where
  read : LinearByteFold.ReadTable
  workers : List WorkerPlan

/-- Materialize the optimizer's selected frames in this translation unit. -/
def Lowering.planWorkers (l : Lowering) (tableWords : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : SelectedWorkers :=
  let read := LinearByteFold.reader l.graph tableWords
  let plans := Optimizer.Workers.select l.graph l.effects l.workerFrames read prepared
  ⟨read,plans.map fun plan => ⟨l.emitter plan.toFrame,plan.bodies⟩⟩

def WorkerPlan.loopSelections (w : WorkerPlan) (goal : Loops.Goal) :=
  (⟨w.toFrame,w.bodies⟩ : Optimizer.Workers.WorkerPlan).loopSelections goal

end Vive.Core.Native
