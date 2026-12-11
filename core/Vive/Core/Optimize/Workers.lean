-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Workers.Frame
import Vive.Core.Optimize.Loops.Offers
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Parallel.Site
import Vive.Core.Optimize.RecordFields
import Vive.Core.Optimize.Loops.Worker
import Vive.Core.CallBounds.Plan

namespace Vive.Core.Optimizer.Workers

def frames (graph : Checked) (procedures : List Procedure) (inputs : InputPlan)
    (banked : String → Bool) (faulty : List String) (finiteInputs : Bool) : List Frame :=
  let products := RecordFields.products graph
  let direct := CallBounds.directCalls <| procedures.filterMap fun w =>
    if banked w.proc.decl.name then none else some w.toWorker
  let finite := Loops.Worker.finite graph procedures inputs finiteInputs fun name => procedures.any fun w =>
    w.proc.decl.name == name && w.ranges.guarded.isEmpty && w.stores.isNone && !faulty.contains name && !banked name
  procedures.map fun w =>
    let name := w.proc.decl.name
    {toProcedure := w, banked := banked name, valueInputs := inputs.getD name [], direct := direct.getD name [],
     recordFields := if Parallel.hasGate w.proc || banked name then {} else RecordFields.plans graph products w.proc w.lowCandidates,
     finiteCaller := finite.callers.find? (·.name == name), finiteRow := finite.rows.find? (·.name == name)}

private def Frame.profileSelections (e : Frame) (offers : Array (Loops.Offer e.proc e.storedWords)) (v : WorkerVariant) :=
  let goals : List Loops.Goal := [.size,.speed]
  if !e.loopLowering || offers.isEmpty then goals.map fun t => (t,{})
  else
    let priced := Loops.Selector.prepare e.loops.info.ranks offers e.loops.policy e.loops.sourceInstructions
    goals.map fun t => (t,priced.choose t (Loops.Worker.available e.toProcedure v.mode e.banked))

/-- Frame-sensitive selection is performed once before prototypes, helper
    declarations, diagnostics and worker bodies consume the same choices. -/
private def Frame.select (e : Frame) (graph : Checked) (effects : EffectPlan) (read : TableReader)
    (prepared : LinearByteFold.PreparedKernels) : WorkerPlan := Id.run do
  let folds := Loops.Worker.folds graph effects e.proc e.loops.info read prepared (e.inBounds · .ordinary) e.deriveFolds
  let candidates := e.loops.candidates
  let mut bodies := []
  for variant in e.variants do
    let byValue := Std.HashSet.ofList (variant.inputs e)
    let outputs := e.proc.decl.args.zipIdx.filterMap fun (s,i) =>
      if s.ty == .word && !byValue.contains i then some i else none
    let records := if e.recordFields.isEmpty then
      Loops.Observed.recordOffers outputs e.proc e.loops.info e.storedWords else #[]
    let extras := Loops.Worker.offers e.loops.info (records ++ e.loops.peeled) folds (if variant == .finite then e.finiteRow else none)
    let selected : SelectedFrame e.proc e.storedWords := ⟨variant,e.profileSelections (candidates ++ extras) variant⟩
    if variant != .finite || selected.uses .finiteFma then bodies := selected :: bodies
  let finiteRow := e.finiteRow.filter fun r => bodies.any (·.uses .finiteFma r.head)
  return {toFrame := {e with finiteRow}, bodies := bodies.reverse}

def select (graph : Checked) (effects : EffectPlan) (frames : List Frame) (read : TableReader)
    (prepared : LinearByteFold.PreparedKernels) : List WorkerPlan :=
  let workers := frames.map fun frame => frame.select graph effects read prepared
  let finite := workers.filterMap fun w => w.finiteRow.map (·.name)
  workers.map fun w =>
    let caller := w.finiteCaller.bind fun c =>
      let calls := c.calls.filter (fun (_,name) => finite.contains name)
      if calls.isEmpty then none else some {c with calls}
    {w with finiteCaller := caller}

theorem frames_member (member : w ∈ frames graph procedures inputs banked faulty finite) :
    w.toProcedure ∈ procedures := by
  obtain ⟨_,origin,rfl⟩ := List.mem_map.mp member
  exact origin

theorem select_member (member : w ∈ select graph summaries candidates reader_ prepared) :
    ∃ frame ∈ candidates, w.toProcedure = frame.toProcedure := by
  obtain ⟨_,chosen,rfl⟩ := List.mem_map.mp member
  obtain ⟨frame,origin,rfl⟩ := List.mem_map.mp chosen
  exact ⟨frame,origin,rfl⟩

end Vive.Core.Optimizer.Workers
