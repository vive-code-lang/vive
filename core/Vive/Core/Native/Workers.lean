import Vive.Core.Parallel.Site
import Vive.Core.Native.Emitter
import Vive.Core.Native.RecordFields
import Vive.Core.CallBounds.Plan

/-! Assemble the plans used to render each specialized worker. -/
namespace Vive.Core.Native

def Emitter.plan (module : Module) (workers : List Optimizer.Procedure) : List Emitter :=
  let workers := workers.map fun w =>
    if module.frames.banked w.proc.decl.name then {w with stores := none, callers := []} else w
  let direct := CallBounds.directCalls (workers.map (·.toWorker))
  let foreigns := module.graph.procs.filterMap (·.decl.foreignSymbol)
  let helper := fun suffix => Id.run do
    let mut name := module.layout.namePrefix ++ suffix
    for _ in foreigns do
      if !foreigns.contains name then break
      name := name ++ "_"
    return name
  let copySymbol := helper "copy_bounded"
  let foldSymbols := Thunk.mk fun _ => FoldSymbols.mk (helper "fold_products") (helper "fold_lane")
  let finite := if module.fpEnvironment && module.admittedByteLoans then FiniteFma.build module.graph module.inputs else {}
  let eligible := finite.rows.filter fun row => workers.any fun w =>
    w.proc.decl.name == row.name && w.ranges.guarded.isEmpty && w.stores.isNone &&
    !module.faulty.contains row.name && !module.frames.banked row.name
  let emitters := workers.map fun w =>
    let caller := (finite.callers.find? (·.name == w.proc.decl.name)).bind fun c =>
      let calls := c.calls.filter fun (_,name) => eligible.any (·.name == name)
      if calls.isEmpty then none else some { c with calls }
    ({ toProcedure := w, toModule := module,
       finiteCaller := caller, finiteRow := eligible.find? (·.name == w.proc.decl.name),
       valueInputs := module.inputs.getD w.proc.decl.name [], direct := direct.getD w.proc.decl.name [],
       recordFields := if Parallel.hasGate w.proc || module.frames.banked w.proc.decl.name then [] else RecordFields.plans module.graph w.proc w.lowCandidates,
       copySymbol, foldSymbols, wordBlock := Vive.Std.WordBlocks.find? module.graph w.proc module.names helper } : Emitter)
  let blocks := emitters.filterMap fun e => (e.wordBlock.bind (·.stream?)).map (e.proc.decl.name, ·)
  if blocks.isEmpty then emitters else emitters.map fun e =>
    if e.boundedCopies.isEmpty then e else
      let streams := e.boundedCopies.filterMap (Vive.Std.WordBlocks.streamAt? blocks)
      { e with blockStreams := streams }

end Vive.Core.Native
