-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.RecordValidation
import Vive.Core.Native.Target
import Vive.Core.Optimize.Loops.Worker

namespace Vive.Core.Native

inductive WorkerVariant where
  | ordinary | range | checked | full | finite
  deriving BEq, Repr

def Emitter.variants (e : Emitter) : List WorkerVariant :=
  if e.ranges.guarded.isEmpty then
    if e.finiteRow.isSome then [.ordinary,.finite] else [.ordinary]
  else if e.checkedInputs.isNone then [.range,.ordinary]
  else if e.stores.isSome then [.range,.checked,.full] else [.range,.checked]

def WorkerVariant.frame (v : WorkerVariant) (e : Emitter) : Emitter :=
  {e with valueInputs := if v == .checked then e.valueInputs ++ e.checkedInputs.getD [] else e.valueInputs}

def WorkerVariant.mode : WorkerVariant → Optimizer.Body
  | .range => .guarded
  | .full => .full
  | _ => .ordinary

private def WorkerVariant.name : WorkerVariant → String
  | .ordinary => "ordinary" | .range => "range" | .checked => "checked"
  | .full => "full" | .finite => "finite"

/-- The native driver's size/speed goal selects the algorithmic plan. -/
abbrev LoopTarget := Loops.Goal

def LoopTarget.test : LoopTarget → String
  | .size => ""
  | .speed => Target.speed

private def LoopTarget.name : LoopTarget → String
  | .size => "size" | .speed => "speed"

private def Emitter.profileSelections (e : Emitter) (offers : Array (Loops.Offer e.proc e.storedWords)) (v : WorkerVariant) :=
  let policy := e.loops.policy
  ([.size,.speed] : List LoopTarget).map fun t =>
    (t, if e.loopLowering then Loops.choose e.loops.info.ranks t offers
      (Loops.Worker.available e.toProcedure v.mode e.banked) policy.prices policy.growthBytes
      (some e.loops.sourceInstructions) policy.histories else {})

structure SelectedFrame (p : CheckedProc) (stored : StoredWord.Plan p) where
  variant : WorkerVariant
  targets : List (LoopTarget × Loops.Selection p stored)

def SelectedFrame.uses (f : SelectedFrame p stored) (kind : Loops.Kind) (head : Option Nat := none) :=
  f.targets.any fun (_,s) => match head with
    | some pc => s.kindAt? pc == some kind
    | none => s.chosen.any (·.kind == kind)

structure WorkerPlan extends Emitter where
  bodies : List (SelectedFrame proc storedWords)

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

/-- Frame-sensitive selection is performed once before prototypes, helper
    declarations, diagnostics and worker bodies consume the same choices. -/
def Emitter.prepareWorker (e : Emitter) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : WorkerPlan := Id.run do
  let folds := Loops.Worker.folds e.graph e.effects e.proc e.loops.info read prepared (e.inBounds · .ordinary) e.deriveFolds
  let candidates := e.loops.candidates
  let mut bodies := []
  for variant in e.variants do
    let frame := variant.frame e
    let records := if frame.recordFields.isEmpty then
      Loops.Observed.recordOffers frame.recordWords e.proc e.loops.info e.storedWords else #[]
    let extras := Loops.Worker.offers e.loops.info (records ++ e.loops.peeled) folds (if variant == .finite then e.finiteRow else none)
    let selected : SelectedFrame e.proc e.storedWords := ⟨variant,e.profileSelections (candidates ++ extras) variant⟩
    if variant != .finite || selected.uses .finiteFma then bodies := selected :: bodies
  let finiteRow := e.finiteRow.filter fun r => bodies.any (·.uses .finiteFma r.head)
  return {toEmitter := {e with finiteRow}, bodies := bodies.reverse}

def Lowering.selectWorkers (l : Lowering) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : List WorkerPlan :=
  let workers := l.emitters.map fun e => e.prepareWorker read prepared
  let finite := workers.filterMap fun w => w.finiteRow.map (·.name)
  workers.map fun w =>
    let caller := w.finiteCaller.bind fun c =>
      let calls := c.calls.filter (fun (_,name) => finite.contains name)
      if calls.isEmpty then none else some {c with calls}
    {w with finiteCaller := caller}

/-- The table reader is shared by selection and rendering of this translation unit. -/
structure SelectedWorkers where
  read : LinearByteFold.ReadTable
  workers : List WorkerPlan

def Lowering.planWorkers (l : Lowering) (tableWords : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : SelectedWorkers :=
  let read := LinearByteFold.reader l.graph tableWords
  ⟨read,l.selectWorkers read prepared⟩

/-- The diagnostic entry point uses the same frame variants, table inputs and
    target selections as ordinary C emission. -/
def WorkerPlan.loopSelections (w : WorkerPlan) (goal : Loops.Goal) : List (String × Loops.Selection w.proc w.storedWords) :=
  w.bodies.flatMap fun frame =>
    frame.targets.filterMap fun (target,selection) =>
      if target == goal then some (frame.variant.name ++ "/" ++ LoopTarget.name target,selection) else none

end Vive.Core.Native
