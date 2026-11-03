-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline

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

@[noinline] private def schedule (graph : Checked) (effects : EffectPlan) (w : Optimizer.Procedure) : Nat :=
  if w.loops.info.regions.isEmpty then 0 else
    (Affine.select graph w.proc w.loops.info w.loops.facts effects).foldl (fun n plan => n + plan.members.size) 0

@[noinline] private def selection (w : Optimizer.Procedure) :=
  (select w.loops .c .speed).chosen.foldl (fun n offer => n + offer.members.size) 0

@[noinline] private def callEffects (graph : Checked) (inputs : InputPlan) : Nat :=
  let effects := EffectPlan.build graph inputs
  graph.procs.foldl (fun n p =>
    let summary := effects.summary p.decl.name
    n + (if summary.pure then 1 else 0) + (if summary.mayFault then 1 else 0)) 0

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
  let effects := EffectPlan.build program.graph program.inputs
  let rows := [
    ← clock rounds "topology" (do return topology (← input.get)),
    ← clock rounds "call-effects" (do return callEffects (← graphInput.get) program.inputs),
    ← clock rounds "scalar-facts" (do return scalarFacts (← input.get)),
    ← clock rounds "affine-schedules" (do return schedule program.graph effects (← input.get)),
    ← clock rounds "selection" (do return selection (← input.get))]
  let members := w.loops.info.regions.foldl (fun n r => n + r.members.size) 0
  let spans := w.loops.facts.foldl (fun n f => n + f.accesses.size) 0
  let dependencies := w.loops.affine.foldl (fun n plan => n + (plan.toRegion.problems plan.kind).length) 0
  IO.println (Json.mkObj [("stages", toJson rows), ("procedure", toJson instanceName),
    ("instance", toJson w.proc.decl.name),
    ("pcs", toJson w.proc.code.size), ("loops", toJson w.loops.info.regions.size),
    ("irreducible", toJson w.loops.info.irreducible.size), ("loop_member_pcs", toJson members),
    ("span_facts", toJson spans), ("offered", toJson w.loops.offers.size),
    ("accepted_affine_obligations", toJson dependencies)]).compress
