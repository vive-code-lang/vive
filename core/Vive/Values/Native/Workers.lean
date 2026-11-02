import Vive.Values.Parallel.Site
import Vive.Values.Native.Emitter
import Vive.Values.Native.RecordFields
import Vive.Values.CallBounds.Plan

/-! Assemble the plans used to render each specialized worker. -/
namespace Vive.Values.Native

def Emitter.plan (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment admittedByteLoans : Bool) (workers : List Optimizer.Procedure) (inputsByName : InputPlan) (frames : Frames) : List Emitter :=
  let workers := workers.map fun w =>
    if frames.banked w.proc.decl.name then {w with stores := none, callers := []} else w
  let direct := CallBounds.directCalls (workers.map (·.toWorker))
  let foreigns := p.procs.filterMap (·.decl.foreignSymbol)
  let helper := fun suffix => Id.run do
    let mut name := layout.namePrefix ++ suffix
    for _ in foreigns do
      if !foreigns.contains name then break
      name := name ++ "_"
    return name
  let copySymbol := helper "copy_bounded"
  let foldSymbols := Thunk.mk fun _ => FoldSymbols.mk (helper "fold_products") (helper "fold_lane")
  let finite := if fpEnvironment && admittedByteLoans then FiniteFma.build p inputsByName else {}
  let eligible := finite.rows.filter fun row => workers.any fun w =>
    w.proc.decl.name == row.name && w.ranges.guarded.isEmpty && w.stores.isNone &&
    !faulty.contains row.name && !frames.banked row.name
  let emitters := workers.map fun w =>
    let caller := (finite.callers.find? (·.name == w.proc.decl.name)).bind fun c =>
      let calls := c.calls.filter fun (_,name) => eligible.any (·.name == name)
      if calls.isEmpty then none else some { c with calls }
    ({ toProcedure := w, layout, frames, names, faulty, fpEnvironment, admittedByteLoans, inputsByName,
       finiteCaller := caller, finiteRow := eligible.find? (·.name == w.proc.decl.name),
       valueInputs := inputsByName.getD w.proc.decl.name [], direct := direct.getD w.proc.decl.name [],
       recordFields := if Parallel.hasGate w.proc || frames.banked w.proc.decl.name then [] else RecordFields.plans p w.proc w.lowCandidates,
       copySymbol, foldSymbols, wordBlock := Vive.Std.WordBlocks.find? p w.proc names helper } : Emitter)
  let blocks := emitters.filterMap fun e => (e.wordBlock.bind (·.stream?)).map (e.proc.decl.name, ·)
  if blocks.isEmpty then emitters else emitters.map fun e =>
    if e.boundedCopies.isEmpty then e else
      let streams := e.boundedCopies.filterMap (Vive.Std.WordBlocks.streamAt? blocks)
      { e with blockStreams := streams }

end Vive.Values.Native
