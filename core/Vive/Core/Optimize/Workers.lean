-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Offers
import Vive.Core.Parallel.Site
import Vive.Core.Optimize.RecordFields
import Vive.Core.Optimize.Loops.Worker
import Vive.Core.CallBounds.Plan

namespace Vive.Core.Optimizer.Workers

/-- The host layout determines how arguments are observed and whether a worker
    carries banks. All algorithm and call-routing choices use these facts. -/
structure Frame extends Procedure where
  banked : Bool
  valueInputs : List Nat
  recordFields : RecordFields.Mapping
  direct : List Nat
  finiteRow : Option FiniteFma.Row
  finiteCaller : Option FiniteFma.Caller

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

/-- A cloned instruction may reuse this direct entry only for the same
    arguments, with no windows to change their extents. -/
def Frame.usesDirect (w : Frame) (pc : Nat) (name : String) (args : List Nat) (windows : List CallWindow) :=
  w.direct.contains pc && windows.isEmpty && match w.proc.code[pc]? with
    | some (.step (.call callee _ actual []) ..) => callee == name && actual == args
    | _ => false

inductive WorkerVariant where
  | ordinary | range | checked | full | finite
  deriving BEq, Repr

def Frame.variants (e : Frame) : List WorkerVariant :=
  if e.ranges.guarded.isEmpty then
    if e.finiteRow.isSome then [.ordinary,.finite] else [.ordinary]
  else if e.checkedInputs.isNone then [.range,.ordinary]
  else if !e.banked && e.stores.isSome then [.range,.checked,.full] else [.range,.checked]

def WorkerVariant.inputs (v : WorkerVariant) (e : Frame) :=
  if v == .checked then e.valueInputs ++ e.checkedInputs.getD [] else e.valueInputs

def WorkerVariant.mode : WorkerVariant → Optimizer.Body
  | .range => .guarded
  | .full => .full
  | _ => .ordinary

def WorkerVariant.name : WorkerVariant → String
  | .ordinary => "ordinary" | .range => "range" | .checked => "checked"
  | .full => "full" | .finite => "finite"

def goalName : Loops.Goal → String
  | .size => "size" | .speed => "speed"

private def Frame.profileSelections (e : Frame) (offers : Array (Loops.Offer e.proc e.storedWords)) (v : WorkerVariant) :=
  let policy := e.loops.policy
  ([.size,.speed] : List Loops.Goal).map fun t =>
    (t, if e.loopLowering then Loops.choose e.loops.info.ranks t offers
      (Loops.Worker.available e.toProcedure v.mode e.banked) policy.prices policy.growthBytes
      (some e.loops.sourceInstructions) policy.histories else {})

structure SelectedFrame (p : CheckedProc) (stored : StoredWord.Plan p) where
  variant : WorkerVariant
  targets : List (Loops.Goal × Loops.Selection p stored)

def SelectedFrame.uses (f : SelectedFrame p stored) (kind : Loops.Kind) (head : Option Nat := none) :=
  f.targets.any fun (_,s) => match head with
    | some pc => s.kindAt? pc == some kind
    | none => s.chosen.any (·.kind == kind)

structure WorkerPlan extends Frame where
  bodies : List (SelectedFrame proc storedWords)

def WorkerPlan.uses (w : WorkerPlan) (kind : Loops.Kind) (head : Option Nat := none) :=
  w.bodies.any (·.uses kind head)

/-- Frame-sensitive selection is performed once before prototypes, helper
    declarations, diagnostics and worker bodies consume the same choices. -/
private def Frame.select (e : Frame) (graph : Checked) (effects : EffectPlan) (read : LinearByteFold.ReadTable)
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

def select (graph : Checked) (effects : EffectPlan) (frames : List Frame) (read : LinearByteFold.ReadTable)
    (prepared : LinearByteFold.PreparedKernels) : List WorkerPlan :=
  let workers := frames.map fun frame => frame.select graph effects read prepared
  let finite := workers.filterMap fun w => w.finiteRow.map (·.name)
  workers.map fun w =>
    let caller := w.finiteCaller.bind fun c =>
      let calls := c.calls.filter (fun (_,name) => finite.contains name)
      if calls.isEmpty then none else some {c with calls}
    {w with finiteCaller := caller}

def WorkerPlan.loopSelections (w : WorkerPlan) (goal : Loops.Goal) : List (String × Loops.Selection w.proc w.storedWords) :=
  w.bodies.flatMap fun frame =>
    frame.targets.filterMap fun (target,selection) =>
      if target == goal then some (frame.variant.name ++ "/" ++ goalName target,selection) else none


theorem frames_member (member : w ∈ frames graph procedures inputs banked faulty finite) :
    w.toProcedure ∈ procedures := by
  obtain ⟨_,origin,rfl⟩ := List.mem_map.mp member
  exact origin

theorem select_member (member : w ∈ select graph summaries candidates reader_ prepared) :
    ∃ frame ∈ candidates, w.toProcedure = frame.toProcedure := by
  obtain ⟨_,chosen,rfl⟩ := List.mem_map.mp member
  obtain ⟨frame,origin,rfl⟩ := List.mem_map.mp chosen
  exact ⟨frame,origin,rfl⟩


def Frame.Routed (w : Frame) (p : Checked) :=
  w.toWorker ∈ CallBounds.plan p ∧ ∀ pc ∈ w.direct, ∃ target ∈ CallBounds.plan p, (w.proc.decl.name,pc) ∈ target.callers

theorem frames_routed (ran : Optimizer.run graph root fresh policy options ctx = .ok result)
    (member : w ∈ frames result.graph result.procedures inputs banked faulty finite) :
    w.Routed result.graph := by
  obtain ⟨proc,source,rfl⟩ := List.mem_map.mp member
  refine ⟨(run_planned ran source).1,?_⟩
  intro pc hit
  obtain ⟨target,chosen,called⟩ := CallBounds.direct_member hit
  obtain ⟨t,exists_,match_⟩ := List.mem_filterMap.mp chosen
  split at match_ <;> try contradiction
  cases match_
  exact ⟨_,(run_planned ran exists_).1,called⟩

theorem select_routed (all : ∀ f ∈ candidates, Frame.Routed f graph)
    (member : w ∈ select graph summaries candidates reader_ prepared) : w.toFrame.Routed graph := by
  obtain ⟨_,chosen,rfl⟩ := List.mem_map.mp member
  obtain ⟨frame,origin,rfl⟩ := List.mem_map.mp chosen
  exact all frame origin

end Vive.Core.Optimizer.Workers
