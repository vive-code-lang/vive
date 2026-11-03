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

/-- Supplying the small loop bound at the call site lets the native compiler
    specialize the worker. All checked operations and outcomes still run. -/
def fixedTripCalls (workers : List Optimizer.Procedure) : Std.HashMap String (List Nat) := Id.run do
  let mut limits : Std.HashMap String (List Nat) := {}
  for w in workers do
    if w.proc.decl.isPrivate && w.proc.decl.foreignSymbol.isNone then
      let params := w.loops.facts.toList.filterMap fun f => do
        let t ← f.trip
        let .reg i := t.limit | none
        guard (t.step == 1 && t.relation == .less && i < w.proc.decl.args.length)
        return i
      unless params.isEmpty do limits := limits.insert w.proc.decl.name params
  let mut calls := {}
  if limits.isEmpty then return calls
  for w in workers do
    let p := w.proc
    let mut sites := []
    for pc in [:p.code.size] do
      let .step (.call name _ actuals _) .. := p.code[pc]! | continue
      if name == p.decl.name then continue
      let some params := limits[name]? | continue
      let small := fun home => (p.graph.valueAt? pc home).any fun
        | .literal n => 4 ≤ n && n ≤ 8
        | _ => false
      if params.any (fun i => actuals[i]?.any small) then sites := pc :: sites
    unless sites.isEmpty do calls := calls.insert p.decl.name sites
  return calls

/-- These alternatives depend on a worker's visible outputs or its specialized
    call context. All other alternatives come directly from the checked body. -/
structure Context (p : CheckedProc) where
  short : List (StructuredLoop.ShortTrip p)
  records : Std.HashMap Nat RecordValidation.Plan
  finite : Option FiniteFma.Row
  folds : List LinearByteFold.Plan

def Context.offers (c : Context p) (info : Info p) : Array Offer := Id.run do
  let offer := fun head kind (cost : Cost) => do
    let region ← info.regions.find? (·.header == head)
    return (⟨head, kind, region.members, [.c], cost, 0⟩ : Offer)
  let mut out := Observed.recordOffers info c.records .c
  for trip in c.short do
    let cost : Cost := {scalar := {branches := 1}, entry := {branches := 1}, addedInstructions := trip.pcs.length}
    if let some o := offer trip.head .short cost then out := out.push o
  for row in c.finite do
    let work : Work := {arithmetic := row.accumulators.length}
    let cost : Cost := {scalar := work + {branches := 1}, grouped := work, lanes := 8,
                        entry := {branches := 1}, addedInstructions := row.accumulators.length}
    if let some o := offer row.head .finiteFma cost then out := out.push o
  for fold in c.folds do
    let cost : Cost := {scalar := {loads := 1, arithmetic := 2, branches := 1}, grouped := {loads := 1, arithmetic := 2},
                        lanes := LinearByteFold.width, entry := {branches := 1}, addedInstructions := LinearByteFold.width}
    if let some o := offer fold.head .linearFold cost then out := out.push o
  return out

def context (w : Optimizer.Procedure) (outputs : Optimizer.FrameOutputs) (recordFields : Bool)
    (folds : List LinearByteFold.Plan) (finite : Option FiniteFma.Row) : Context w.proc :=
  { short := w.loops.structuredLoops.filterMap (·.short?)
    records := if recordFields then {} else Observed.records outputs w.proc w.loops.info
    finite, folds }

def select (w : Optimizer.Procedure) (extras : Array Offer) (goal : Goal)
    (mode : Optimizer.Body) (banked : Bool) (target : Offer → Bool) : Selection :=
  Loops.select w.loops .c goal extras fun o => target o && match o.kind with
    | .counted => w.loops.counted.any fun l => l.head == o.entry &&
        (l.rows.isSome || l.fields.any fun f => !w.inBounds f.pc mode)
    | .structured => w.loops.structuredLoops.any fun l =>
        l.head == o.entry && (l.limit matches .lit _)
    | .ordered | .span | .affine | .lanes | .channels => !banked
    | _ => true

def folds (graph : Checked) (p : CheckedProc) (info : Info p)
    (read : LinearByteFold.ReadTable) (prepared : LinearByteFold.PreparedKernels) :=
  info.regions.toList.filterMap fun r => LinearByteFold.planAt? graph read prepared p r.header

end Vive.Core.Loops.Worker
