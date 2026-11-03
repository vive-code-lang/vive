import Vive.Core.Parallel.Site
import Vive.Core.Native.Emitter
import Vive.Core.Native.RecordFields
import Vive.Core.CallBounds.Plan
import Vive.Core.Optimize.Loops.Worker

/-! Assemble the plans used to render each specialized worker. -/
namespace Vive.Core.Native

def Emitter.plan (module : Module) (workers : List Optimizer.Procedure) : List Emitter :=
  let workers := workers.map fun w =>
    if module.frames.banked w.proc.decl.name then {w with stores := none, callers := []} else w
  let direct := CallBounds.directCalls (workers.map (·.toWorker))
  let helper := module.helperSymbols
  let copySymbol := helper "copy_bounded"
  let foldSymbols := Thunk.mk fun _ => FoldSymbols.mk (helper "fold_products") (helper "fold_lane")
  let finite := Loops.Worker.finite module.graph workers module.inputs
    (module.fpEnvironment && module.admittedByteLoans) fun name => workers.any fun w =>
      w.proc.decl.name == name && w.ranges.guarded.isEmpty && w.stores.isNone &&
      !module.faulty.contains name && !module.frames.banked name
  let fixedTrips := Loops.Worker.fixedTripCalls workers
  let emitters := workers.map fun w =>
    let w := {w with inlineCalls := w.inlineCalls ++ fixedTrips[w.proc.decl.name]?.getD []}
    ({ toProcedure := w, toModule := module,
       finiteCaller := finite.callers.find? (·.name == w.proc.decl.name),
       finiteRow := finite.rows.find? (·.name == w.proc.decl.name),
       valueInputs := module.inputs.getD w.proc.decl.name [], direct := direct.getD w.proc.decl.name [],
       recordFields := if Parallel.hasGate w.proc || module.frames.banked w.proc.decl.name then [] else RecordFields.plans module.graph w.proc w.lowCandidates,
       copySymbol, foldSymbols, wordBlock := WordBlocks.find? module w.proc helper } : Emitter)
  let blocks := emitters.filterMap fun e => (e.wordBlock.bind (·.stream?)).map (e.proc.decl.name, ·)
  if blocks.isEmpty then emitters else emitters.map fun e =>
    if e.loops.boundedCopies.isEmpty then e else
      let streams := e.loops.boundedCopies.filterMap (WordBlocks.streamAt? blocks)
      { e with blockStreams := streams }

end Vive.Core.Native
