-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Plan
import Vive.Core.Optimize.CallPlan
import Vive.Core.Optimize.Compaction.Vacancy
import Vive.Core.Optimize.SlotRestore
import Vive.Core.Optimize.ElementCheck
import Vive.Core.Optimize.Elision.Table
import Vive.Core.Optimize.Initialization.Observed
import Vive.Core.Optimize.Loops.Schedule
import Vive.Core.BytePrefix
import Vive.Core.CursorBounds
import Vive.Core.WordNarrow.Shift

/-! The optimizer's result and the queries used to render a worker. -/
namespace Vive.Core.Optimizer

structure Inspection (p : CheckedProc) where
  differences : GapPlan.Plan p
  frames : Elision.Frames
  accesses : Elision.Rows

structure Procedure extends CallBounds.Worker where
  wordGuards : Bool := true
  deriveFolds : Bool := true
  loopLowering : Bool := true
  inspection : Option (Inspection proc) := none
  caseDecisions : Array (Option Bool) := #[]
  bitDemand : BitDemand.Plan := {}
  wordDecisions : Std.HashMap Nat Bool := {}
  callContext : Option ContextCalls.Choice := none
  freshOwners : Initialization.Plan := {}
  elisions : Elision.Table toWorker
  checkedInputs : Option (List Nat)
  bytePrefix : Option (BytePrefix.Entry proc)
  /-- Values of these words always fit in 32 bits. -/
  narrowWords : WordNarrow.Selection
  /-- Retaining the low 32 bits suffices at every use. -/
  lowWords : WordNarrow.Selection
  storedWords : StoredWord.Plan proc
  loops : Loops.Plans proc storedWords
  cursors : CursorBounds.Plan proc
  vacancies : CursorVacancy.Plan proc
  restores : Thunk (Array (Option SlotRestore.Vacancy))
  knownCells : Thunk (Array (Option ElementCheck.Claim)) := Thunk.pure #[]

def Procedure.readField (w : Procedure) (pc : Nat) (layout : ByteLayout) : BitDemand.Footprint :=
  if w.loops.pairedReads.contains pc then .full layout else w.bitDemand.read pc layout

def Procedure.bounds (p : Procedure) := p.elisions.data

/-- The constant outcome of an ordinary word comparison, in emission order. -/
@[inline] def Procedure.wordDecision? (p : Procedure) (pc : Nat) (cmp : Cmp) (x y : Arg) : Option Bool :=
  if x == y then some (cmp.eval 0 0) else
  p.wordDecisions[pc]? <|>
    if p.wordGuards && p.storedWords.isSome then p.storedWords.comparison? pc cmp x y else none

def Procedure.inBounds (p : Procedure) (pc : Nat) (body := Body.ordinary) : Bool :=
  p.elisions.at pc body

structure Program extends CallPlan where
  effects : EffectPlan
  inputs : InputPlan
  procedures : List Procedure

end Vive.Core.Optimizer
