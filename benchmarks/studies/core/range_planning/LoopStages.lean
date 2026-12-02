-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Loops.Worker

open Lean Vive.Core Vive.Core.Loops

@[noinline] private def topology (worker : Optimizer.Procedure) :=
  let info := discover worker.proc
  info.regions.foldl (fun n r => n + r.latches.size + r.exits.size) info.irreducible.size

@[noinline] private def scalarFacts (worker : Optimizer.Procedure) : Nat := Id.run do
  let regions := worker.loops.info.regions
  if regions.isEmpty then return 0
  let definitions := Definitions.build worker.proc
  let mut count := 0
  for (r,f) in regions.zip worker.loops.facts do
    let found := definitions.facts r f.guards
    count := count + found.recurrences.size + found.accesses.size + (if found.trip.isSome then 1 else 0)
  return count

@[noinline] private def inputFacts (program : Optimizer.Program) (root : String) (effects : EffectPlan) : Nat := Id.run do
  if program.procedures.all (·.loops.info.regions.isEmpty) then return 0
  let words := Inputs.build program.graph root (some program.inputs) (Lanes.Helpers.wordOutputs? effects)
  let mut count := 0
  for w in program.procedures do
    for region in w.loops.info.regions do count := count + (words.atHeader w.proc region).length
  return count

@[noinline] private def recipes (inputs : InputPlan) (effects : EffectPlan) (w : Optimizer.Procedure) : Nat :=
  let found := Recipes.plan w.proc w.loops.info inputs effects (w.bounds.map (·.ordinary)) w.storedWords w.lowCandidates
  found.offers.size + found.peeled.size

@[noinline] private def ordered (graph : Checked) (effects : EffectPlan) (w : Optimizer.Procedure) : Nat := Id.run do
  if w.loops.info.regions.isEmpty then return 0
  let defs := Definitions.build w.proc {} w.loops.info effects
  let ranges := Thunk.mk fun _ => SSA.WordFacts.contextOf w.proc #[]
  let mut count := 0
  for (r,f) in w.loops.info.regions.zip w.loops.facts do
    let ordinary := Thunk.mk fun _ => if f.guards.isEmpty then f else defs.facts r
    let proposal := Ordered.select graph w.proc r f defs ordinary (fun pc => w.inBounds pc) ranges
    if (proposal.offer.bind (·.validated? (Thunk.mk fun _ => defs))).isSome then count := count + 1
  return count

@[noinline] private def lanes (effects : EffectPlan) (w : Optimizer.Procedure)
    (words : Region → List (Nat × UInt64)) : Nat :=
  let candidates := (w.loops.info.regions.zip w.loops.facts).filterMap fun (r,f) =>
    Lanes.plan? effects w.proc r f (words r)
  let views := candidates.foldl (fun vs plan => plan.backingViews vs) #[]
  let candidates := if views.isEmpty then candidates else
    let backing := effects.backings w.proc views
    candidates.map (·.withBacking backing)
  candidates.foldl (fun n plan => n + plan.spans.length) 0

@[noinline] private def schedule (graph : Checked) (effects : EffectPlan) (w : Optimizer.Procedure)
    (words : Region → List (Nat × UInt64)) : Nat :=
  if w.loops.info.regions.isEmpty then 0 else
    (Affine.select graph w.proc w.loops.info w.loops.facts effects words).foldl
      (fun n plan => if plan.validates w.loops.info effects then n + plan.members.size else n) 0

@[noinline] private def selection (w : Optimizer.Procedure) :=
  (choose w.loops.info.ranks .speed w.loops.candidates (Worker.available w .ordinary false)).chosen.foldl (fun n offer => n + offer.members.size) 0

@[noinline] private def callEffects (graph : Checked) (inputs : InputPlan) : Nat :=
  let effects := EffectPlan.build graph inputs
  graph.procs.foldl (fun n p =>
    let summary := effects.summary p.decl.name
    n + (if summary.pure then 1 else 0) + (if summary.mayFault then 1 else 0)) 0

@[noinline] private def bitFacts (graph : Checked) (root : String)
    (arguments : String → Array (Option UInt64)) : Nat :=
  (BitDemand.program graph root arguments).fold (fun n _ p => n + p.windows.size + p.decisions.size) 0

@[noinline] private def contexts (graph : Checked) (root : String) (retained : InputPlan) : Nat :=
  (ContextCalls.prepare graph root retained).choices.fold (fun n _ c => n + c.sites + c.residualWork) 0

private def clock (rounds : Nat) (name : String) (action : IO Nat) : IO Json := do
  let mut score := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do score := score + (← action)
  let elapsed := (← IO.monoNanosNow) - start
  return Json.mkObj [("stage", toJson name), ("elapsed_ns", toJson elapsed),
    ("rounds", toJson rounds), ("witness", toJson score)]

def main (args : List String) : IO Unit := do
  let [path, root, instanceName, repeats] := args | throw (IO.userError "expected PATH ROOT INSTANCE ROUNDS")
  let some rounds := repeats.toNat? | throw (IO.userError "invalid rounds")
  let source ← Vive.Compiler.load path
  let (concrete, names) ← IO.ofExcept (source.reachableNamed root)
  let program ← IO.ofExcept (Optimizer.run concrete root)
  let workers := program.procedures.filter fun w =>
    w.proc.decl.name == instanceName || names.any fun (original,symbol) =>
      original.name == instanceName && symbol == w.proc.decl.name
  let [w] := workers | throw (IO.userError s!"expected one instance of {instanceName}, found {workers.map (·.proc.decl.name)}")
  let input ← IO.mkRef w
  let graphInput ← IO.mkRef program.graph
  let programInput ← IO.mkRef program
  let effects := EffectPlan.build program.graph program.inputs
  let known := Thunk.mk fun _ => Inputs.build program.graph root (some program.inputs) (Lanes.Helpers.wordOutputs? effects)
  let words := Std.HashMap.ofList (w.loops.info.regions.toList.map fun r =>
    (r.header, known.get.atHeader w.proc r))
  let atHeader := fun (r : Region) => words.getD r.header []
  let retained := InputPlan.analyze concrete
  let sourceEffects := EffectPlan.build concrete retained
  let simplified ← IO.ofExcept <| concrete.procs.mapM fun q =>
    Optimizer.rewriteThrough q retained sourceEffects {}
  let contextInput ← IO.mkRef {concrete with procs := simplified}
  let byName := Thunk.mk fun _ => program.graph.proceduresByName
  let rows := [
    ← clock rounds "topology" (do return topology (← input.get)),
    ← clock rounds "root-literal-inputs" (do return inputFacts (← programInput.get) root effects),
    ← clock rounds "call-effects" (do return callEffects (← graphInput.get) program.inputs),
    ← clock rounds "call-specialization" (do return contexts (← contextInput.get) root retained),
    ← clock rounds "bit-demand" (do return bitFacts (← graphInput.get) root known.get.arguments),
    ← clock rounds "fresh-owner-writes" (do return (Initialization.select byName (← input.get).proc).size),
    ← clock rounds "channel-recurrences" (do
      let w ← input.get
      return (Channels.select effects w.proc w.loops.info).foldl (fun n a => n+a.carried.size+a.body.terms.size) 0),
    ← clock rounds "scalar-facts" (do return scalarFacts (← input.get)),
    ← clock rounds "recipes" (do return recipes program.inputs effects (← input.get)),
    ← clock rounds "ordered-schedules" (do return ordered program.graph effects (← input.get)),
    ← clock rounds "lane-schedules" (do return lanes effects (← input.get) atHeader),
    ← clock rounds "affine-schedules" (do return schedule program.graph effects (← input.get) atHeader),
    ← clock rounds "selection" (do return selection (← input.get))]
  let members := w.loops.info.regions.foldl (fun n r => n + r.members.size) 0
  let spans := w.loops.facts.foldl (fun n f => n + f.accesses.size) 0
  let dependencies := w.loops.offers.foldl (init := 0) fun n o => match o.implementation with
    | .affine plan => n + (plan.toRegion.problems plan.kind).length | _ => n
  IO.println (Json.mkObj [("stages", toJson rows), ("procedure", toJson instanceName),
    ("instance", toJson w.proc.decl.name),
    ("pcs", toJson w.proc.code.size), ("loops", toJson w.loops.info.regions.size),
    ("irreducible", toJson w.loops.info.irreducible.size), ("loop_member_pcs", toJson members),
    ("span_facts", toJson spans), ("offered", toJson w.loops.offers.size),
    ("storage_sites", toJson w.loops.storage.sites.size),
    ("live_links", toJson (w.loops.storage.sites.countP (·.liveLinks))),
    ("accepted_affine_obligations", toJson dependencies)]).compress
