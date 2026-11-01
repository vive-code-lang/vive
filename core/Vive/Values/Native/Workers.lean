import Vive.Values.Parallel.Site
import Vive.Values.Native.Emitter
import Vive.Values.Native.RecordFields
import Vive.Values.RemainingPlan
import Vive.Values.ReferenceHistory
import Vive.Values.LowWordPlan
import Vive.Values.WordDemand
import Vive.Values.WordNarrow
import Vive.Values.WordInputs.Select
import Vive.Values.CallBounds.Plan

/-! Assemble the plans used to render each specialized worker. -/
namespace Vive.Values.Native

def Emitter.plan (p : Checked) (layout : Layout) (names faulty : List String)
    (fpEnvironment admittedByteLoans : Bool) (workers : List CallBounds.Worker) (inputsByName : InputPlan) (frames : Frames) (flows : WordFlow.Plans) : List Emitter :=
  let workers := workers.map fun w =>
    if (flows.getD w.proc.decl.name {}).version.isSome then {w with ranges := {}, stores := none}
    else if frames.banked w.proc.decl.name then {w with stores := none} else w
  let direct := CallBounds.directCalls workers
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
    let narrow := WordNarrow.select p w.proc
    let cursors := CursorBounds.select w.proc
    let groups := FixedGroups.Preflight.analyze w.proc
    let arity := (!narrow.isEmpty || !cursors.isEmpty || !groups.isEmpty) && Reference.incomingArity p w.proc
    let checkedInputs := if !w.ranges.guarded.isEmpty && Range.outlinesFallback w.ranges.guards then
      some (if w.proc.decl.body.any (·.tailCall) then [] else WordInputs.select w.proc)
      else none
    let joined := Parallel.hasGate w.proc
    let low := if joined then [] else LowWord.select w.proc
    let storedWords := StoredWord.analyze w.proc
    let storage := if joined then low else
      (WordDemand.analyze w.proc storedWords).elim low fun c =>
        if low.all (WordDemand.narrow c.mask) then c.locals else low
    let caller := (finite.callers.find? (·.name == w.proc.decl.name)).bind fun c =>
      let calls := c.calls.filter fun (_,name) => eligible.any (·.name == name)
      if calls.isEmpty then none else some { c with calls }
    ({ layout, frames, flow := flows.getD w.proc.decl.name {}, names, faulty, fpEnvironment, admittedByteLoans, inputsByName, proc := w.proc,
       finiteCaller := caller, finiteRow := eligible.find? (·.name == w.proc.decl.name),
       checkedInputs, valueInputs := inputsByName[w.proc.decl.name]?.getD [], remaining := Remaining.analyze w.proc,
       fixedBytes := FixedBytes.analyze w.proc, fixedGroups := if arity then groups else [],
       storedWords,
       signedProducts := SignedProduct.analyze w.proc, ranges := w.ranges, stores := w.stores,
       direct := direct.getD w.proc.decl.name [],
       narrowWords := if arity then narrow else [],
       lowWords := storage, recordFields := if joined || frames.banked w.proc.decl.name then [] else RecordFields.plans p w.proc low,
       strips := StripLoop.select w.proc low,
       boundedCopies := BoundedCopy.select w.proc, copySymbol, foldSymbols,
       structuredLoops := if joined then [] else StructuredLoop.select w.proc,
       wordBlock := Vive.Std.WordBlocks.find? p w.proc names helper,
       cursors := if arity then cursors else [],
       vacancies := CursorVacancy.select w.proc } : Emitter)
  let blocks := emitters.filterMap fun e => (e.wordBlock.bind (·.stream?)).map (e.proc.decl.name, ·)
  if blocks.isEmpty then emitters else emitters.map fun e =>
    if e.boundedCopies.isEmpty then e else
      let streams := e.boundedCopies.filterMap (Vive.Std.WordBlocks.streamAt? blocks)
      { e with blockStreams := streams }

end Vive.Values.Native
