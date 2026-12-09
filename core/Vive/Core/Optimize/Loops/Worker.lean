-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.FiniteFma
import Vive.Core.Optimize.Pipeline
import Vive.Core.Optimize.LinearByteFold
import Vive.Core.Optimize.Loops.Observed
import Vive.Core.Optimize.Loops.Select

namespace Vive.Core.Loops.Worker

/-- A worker can be specialized for finite inputs only when the callers that
    issue the guarded call and the callee that executes it use the same ABI. -/
def finite (graph : Checked) (workers : List Optimizer.Procedure) (inputs : InputPlan) (supported : Bool)
    (eligible : String → Bool) : FiniteFma.Plan := Id.run do
  unless supported do return {}
  let byName := Std.HashMap.ofList (workers.map fun w => (w.proc.decl.name, w))
  let headers := fun name => (byName[name]?).elim #[] (fun w => w.loops.info.regions.map (·.header))
  let enclosing := fun name pc => do
    let w ← byName[name]?
    (w.loops.info.regions.zip w.loops.facts).findSome? fun (region, f) => do
      guard (region.contains pc)
      let t ← f.trip
      let .reg limit := t.limit | none
      guard ((w.proc.decl.args[limit]?).any fun s => s.ty == .word && s.live)
      return limit
  let candidates := FiniteFma.build graph inputs headers enclosing
  let rows := candidates.rows.filter fun row => eligible row.name
  let callers := candidates.callers.filterMap fun caller =>
    let calls := caller.calls.filter fun (_, name) => rows.any (·.name == name)
    if calls.isEmpty then none else some {caller with calls}
  return ⟨rows, callers⟩

/-- These alternatives depend on a worker's visible outputs or its specialized
    call context. All other alternatives come directly from the checked body. -/
def offers (info : Info p) (initial : Array (Offer p stored))
    (folds : List LinearByteFold.Plan) (finite : Option FiniteFma.Row) : Array (Offer p stored) := Id.run do
  let offer := fun head implementation (cost : Cost) => do
    let region ← info.atHeader? head
    return (⟨head, implementation, region.members, cost, 0⟩ : Offer p stored)
  let mut out := initial
  for row in finite do
    let work : Work := {arithmetic := row.accumulators.length}
    let cost : Cost := {scalar := work + {branches := 1}, grouped := work, lanes := 8,
                        entry := {branches := 1}, addedInstructions := row.accumulators.length}
    if let some o := offer row.head (.finiteFma row) cost then out := out.push o
  for fold in folds do
    let cost : Cost := {scalar := {loads := 1, arithmetic := 2, branches := 1}, grouped := {loads := 1, arithmetic := 2},
                        lanes := LinearByteFold.width, entry := {branches := 1}, addedInstructions := LinearByteFold.width,
                        constantBytes := fold.kernel.size * 4}
    if let some o := offer fold.head (.linearFold fold) cost then out := out.push o
  return out

def available (w : Optimizer.Procedure) (mode : Optimizer.Body) (banked : Bool)
    (o : Offer w.proc w.storedWords) : Bool :=
  match o.implementation with
  | .lap (.fitted l) => !l.windows.isEmpty || l.rows.isSome || l.fields.any fun f => !w.inBounds f.pc mode
  | .ordered _ | .affine _ | .lanes _ | .splitLanes _ | .callLanes .. | .channels _ => !banked
  | _ => true

def folds (graph : Checked) (effects : EffectPlan) (p : CheckedProc) (info : Info p)
    (read : LinearByteFold.ReadTable) (prepared : LinearByteFold.PreparedKernels) (readFits : Nat → Bool) (derive : Bool) :=
  let live := LinearByteFold.Transition.liveness p readFits
  info.regions.toList.filterMap fun r => LinearByteFold.planAt? graph effects read prepared p info r live derive

end Vive.Core.Loops.Worker
