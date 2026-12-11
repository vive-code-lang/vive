-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Imports
import Vive.Compiler.Package.Recipes
import Vive.Compiler.Package.Specialization
import Vive.Core.Optimize.EffectSummary

/-! Select the checked workers, assign object boundaries and build
    the requested native recipes from one link configuration. -/
namespace Vive.Compiler.Package
open Core

/-- A slice can omit hosts and can reach a requested host through a
    different anchor. Only an emitted host needs its binding here. -/
def Workers.missingHost (workers : Workers) (exports : List Export) (mask : Option (Std.HashSet String)) :=
  mask.bind fun chosen => exports.find? fun e =>
    e.host && chosen.contains e.symbol && !workers.index.concrete.contains e.name

def Workers.presentHosts (workers : Workers) (exports : List Export) :=
  exports.filterMap fun e =>
    if e.host then workers.index.concrete[e.name]?.map (fun n => ProcInstance.mk n []) else none

def Workers.checkHosts (workers : Workers) (exports : List Export)
    (mask : Option (Std.HashSet String) := none) : Result _root_.Unit := do
  if let some missing := workers.missingHost exports mask then
    throw s!"selected host '{missing.symbol}' has no source worker '{missing.name}'"
  let g := workers.graph
  -- Specialization already took the union of the roots. Mixed host/archive
  -- requests need only one further traversal, over the host roots together.
  if exports.all (·.host) then Capabilities.checkCallable g
  else if exports.any (·.host) then
    let reachable ← g.instancesFrom (workers.presentHosts exports)
    Capabilities.checkCallable {g with procs := reachable.map fun i => workers.byName[i.name]!}

def Placement.prepare (program : Checked) (exports : List Export) (trusted : List String)
    (config : LinkConfig) : Result Placement := do
  let workers ← Workers.prepare program (rootsFor config.selection exports) trusted config.archive
  let mask := Selection.mask config.selection
  workers.checkHosts exports mask
  let options := config.recipes
  let g := workers.graph
  let byName := workers.byName
  let inputs := InputPlan.analyze g
  let effects := EffectPlan.build g inputs {
    lookup := fun n k => (options.summaries[n]?).getD (CallSummary.unknown k)
    isCallback := (HostView.ABI.direct none).isCallback }
  let policies ← g.callPolicies []
  let flags := environment g
  let grants ← originGrants g
  let standalone := config.hostOnly exports
  let residents := Std.HashMap.ofList g.residentEdits
  let deps := Package.dependencies residents
  let head := workers.headerEntries deps exports options.separate
  let images := workers.rowImages (standalone && options.inlineCalls) deps
  let nodes := g.procs.map fun q =>
    (q.decl.name, describe workers residents flags config.closed standalone q head (images[q.decl.name]?.any (·.complete)))
  let convention ← Convention.prepare workers flags standalone nodes config.objects config.selection head
  let bankWrites ← BankEffects.byteBankWrites g byName convention.banked
  let abis : WorkerABIs g := {byName, inputs, flags, grants, policies, banked := convention.banked, bankWrites}
  let headers := workers.headerWorkers residents exports
  let entries := candidates workers convention deps exports config.objects config.closed config.selection headers
  let facts := WorkerFacts.build g fun n =>
    boundary g.records byName[n]! (fun _ => abis.entry n n) (flags.getD n 0) (effects.published n n) (head.scalar n) images[n]?
  -- An incremental request can name hosts outside the selected graph.
  let localRoots := exports.filterMap fun e =>
    if e.localBodies then workers.index.concrete[e.name]? else none
  let boundaries := Std.HashSet.ofList entries
  let boundEntries := exports.foldl workers.addBoundEntry {}
  let prices := Std.HashMap.ofList (nodes.map fun (n,node) => (n,node.price))
  -- A sliced plan sees only some callers. Reuse the complete link's
  -- counts until a change to its call graph forces a global replan.
  let single : List String := match config.selection with
    | some slice => slice.singleUses
    | none => if !convention.hostOnly then [] else
      let counts := hostCounts (exports.map workers.exportRoot ++ nodes.flatMap (·.2.calls))
      entries.filter fun n => counts[n]? == some 1
  -- Compute the eligible set once if any root needs to import bodies.
  let localCopies := Thunk.mk fun _ => boundaries.filter fun n =>
    (prices.getD n none).isSome && !convention.banked n
  return { workers, convention, closed := config.closed, editors := residents, retained := inputs, mask, facts, boundaries, images, prices
           localRoots := .ofList localRoots, headerWorkers := .ofList headers, localCopies, singleUses := {names := single}, boundEntries
           entries := entries.filter (wanted mask), nodes }

/-- An implicit drop needs a stable entry across object boundaries, including
    when a value escapes into an opaque host store. Only link reachable drops. -/
private def cleanupRoots (p : Checked) (roots : List String) : Result (List Export) := do
  unless p.records.any (fun r => (r.disposer.bind StorageProvider.worker?).isSome) do return []
  let some select := StorageProvider.required? p.records | return []
  let index := p.proceduresByName
  let edges := fun (inst : ProcInstance) => do
    let calls ← p.indexedCallees index inst
    let q := index[inst.name]!
    let bindings := q.decl.params.zip inst.types
    let storage ← select (q.decl.slots.map fun s => s.ty.subst bindings)
    let drops := storage.filterMap (·.2.callee?)
    return calls ++ drops.map fun n => (⟨n,[]⟩ : ProcInstance)
  let used ← ProcInstance.reachableFromRoots (roots.map fun n => ⟨n,[]⟩) edges
  let names := Std.HashSet.ofList (used.map (·.name))
  let targets := (p.records.filterMap (·.disposer)).eraseDups
  return targets.filterMap fun d => do
    let name ← StorageProvider.worker? d
    guard (names.contains name)
    return {name, symbol := StorageProvider.symbol d}

def plan (program : Checked) (exports : List Export) (trusted : List String)
    (config : LinkConfig := {}) : Result LinkPlan := do
  let layout ← Placement.prepare program exports trusted config
  layout.link exports config.recipes

abbrev LinkRequest.planLinked (r : LinkRequest) (program : Checked) (units : List Unit) : Result LinkPlan :=
  plan program r.exports r.trusted (r.config units)

/-- Plan over the decoded units in the driver's package order. -/
def LinkRequest.compile (r : LinkRequest) (units : List Unit) : Result LinkPlan := do
  let program ← link units
  r.planLinked program units

/-- Disposing a record is an implicit call. Make it an ordinary private
    link root before selecting workers and grants. -/
def LinkRequest.explicitRoots (r : LinkRequest) (program : Checked) : Result LinkRequest := do
  if r.exports.any (fun e => e.symbol.startsWith StorageProvider.cleanupPrefix) then
    throw "reserved cleanup entry name"
  let cleanup ← cleanupRoots program (rootsFor r.selection r.exports)
  if cleanup.isEmpty then return r
  let selection := r.selection.map fun s => {s with roots := s.roots ++ cleanup.map (·.name)}
  return {r with exports := r.exports ++ cleanup,selection}

def LinkRequest.compileSources (request : LinkRequest) (units : List Unit) : Result LinkPlan := do
  let program ← link units
  let r ← request.explicitRoots program
  r.planLinked program units

end Vive.Compiler.Package
