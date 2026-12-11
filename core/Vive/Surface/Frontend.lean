-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.ModuleGraph.Capture
import Vive.Surface.NameSupply
import Vive.Surface.Resolve
import Vive.Surface.Profiles.FailureScopes
import Vive.Surface.Pipeline
import Vive.Surface.Pipeline.Lower
import Vive.Surface.Profiles
import Vive.Surface.Operations
import Vive.Surface.Provider.Options
import Vive.Surface.Ownership.TerminalTails

namespace Vive.Surface

/-- The elaborated graph pairs authored names with their physical call and ownership plans.
    It can be consumed by tools, a physical Core import, or native export. -/
structure Frontend extends Pipeline where
  graph : ModuleGraph
  linked : Linked
  provider : Option Provider.Catalog
  operations : Option Operations.Units := none
  failureScopes : Profiles.FailureScopes.Profile := {}
  terminalTails : Option Ownership.TerminalTails.Plan := none
  deriving Inhabited

namespace Frontend

structure Options where
  features : Lean.Json := .null
  providerOptions : Lean.Json := .null
  profile : Option String := none
  refusalEvidence : Bool := false

/-- File-backed and in-memory modules take the same path to a checked program.
    File I/O and decoding a checked Core provider are handled by the caller. -/
def admit (graph : ModuleGraph) (provider : Option Provider.Catalog := none) (options : Options := {}) : Except String Frontend := do
  let provider := provider.map fun c => {c with access := Provider.Access.ofJson options.providerOptions}
  let units := graph.modules.map fun u => (u.label,u.parsed)
  let entry := graph.modules[0]!
  let lexical := Profiles.Graph.ofModules units
  let failureScopes ← Profiles.FailureScopes.admitGraph lexical options.features
  for dep in graph.modules.extract 1 graph.modules.size do
    Operations.checkImport dep.label dep.parsed
  let operationOptions := Operations.Options.ofWire options.features options.providerOptions
  let ops ← Operations.checkModule entry.label entry.parsed provider operationOptions
  if let some operations := ops then
    let pipeline : Pipeline := {units, checked := {types := {},functions := #[]}, providers := {}, ownership := {}}
    return {toPipeline := pipeline, graph, linked := default, provider, operations := some operations}
  let mode := if options.profile == some "control" then
    Profiles.Mode.control ((options.providerOptions.getObjValAs? Bool "experimentalByteViews").toOption.getD false)
    else .normal
  lexical.admit mode
  let expanded ← graph.modules.mapM fun unit => do
    return {unit with parsed := ← Operations.expandProjections unit.label unit.parsed provider operationOptions}
  let linked ← linkGraph {graph with modules := expanded} provider.isSome
  let requests := (options.features.getObjValAs? (Array String) "single_owner_functions").toOption.getD #[]
  let mut singleOwner : Std.HashSet String := {}
  for name in requests do
    let n := linked.publicNames.getD name name
    unless linked.origins.contains n do failAt entry.label entry.parsed.name.toSite "S_RESOURCE" s!"unknown single-owner function '{name}'"
    singleOwner := singleOwner.insert n
  let context : TypeEnv := {contextualPositions := mode == .normal && options.profile != some "scalar-0/internal-byte-views"}
  let pipeline <- Pipeline.checkUnits linked.units context provider linked.publicDeclarations {} singleOwner options.refusalEvidence
  let mut linked := linked
  for f in pipeline.checked.functions do
    if let some origin := f.templateOrigin then
      let some authored := linked.origins[origin.declaration]? | throw s!"missing template origin for {origin.declaration}"
      linked := {linked with origins := linked.origins.insert f.decl.name.text {authored with public := false}}
  let terminalTails ← if failureScopes.terminalSharing then
    some <$> Ownership.TerminalTails.plan pipeline.checked pipeline.ownership graph.modules else pure none
  return {toPipeline := pipeline, graph, linked, provider, failureScopes, terminalTails}

def physical (p : Frontend) (targets : Std.HashMap String String := {}) :
    Except String (Std.HashMap String ProcedureLayout × AuthoredNames) := do
  let graph := p.graph
  let linked := p.linked
  let reserved := p.provider.elim {} fun api => api.procedures
  let mut used := Std.HashSet.ofList reserved.keys
  -- The root emits its place declarations alongside lowered value functions,
  -- including procedures that no value function calls.
  if let some frame := graph.frames[graph.root]? then
    for d in frame.unit.declarations do
      if let some proc := d.procedure then used := used.insert proc.name
  for (_,target) in targets do used := used.insert target
  for (name,origin) in linked.origins do
    if origin.moduleName == graph.root then used := used.insert name
  let mut authoredNames : AuthoredNames := {}
  let mut layouts : Std.HashMap String ProcedureLayout := {}
  let mut serial := 0
  for f in p.checked.functions do
    let name := f.decl.name.text
    let some origin := linked.origins[name]? | throw s!"unknown source origin for '{name}'"
    if let some target := targets[name]? then
      layouts := layouts.insert name (defaultLayout p.checked.types f target true)
      continue
    let mut symbol := name
    let localMember := origin.moduleName == graph.root
    if !localMember || f.templateOrigin.isSome || reserved.contains name then
      let (i,fresh) := NameSupply.first used.contains "surface_link_" serial
      symbol := fresh
      serial := i+1
      used := used.insert symbol
    if !localMember || symbol != origin.name then
      authoredNames := authoredNames.insert symbol (origin.path, origin.name)
    layouts := layouts.insert name (defaultLayout p.checked.types f symbol (!(localMember && origin.public)))
  return (layouts,authoredNames)

def lowerLinked (p : Frontend) (targets : Std.HashMap String String := {}) : Except String LinkedModule := do
  let (layouts,authoredNames) ← p.physical targets
  let graph := p.graph
  let entry := graph.modules[0]!
  let functions := p.checked.functions.filter fun f => !targets.contains f.decl.name.text
  let program := {p.toPipeline with checked := {p.checked with functions}}
  let groups ← program.lowerUnits layouts
  let paths := Std.HashMap.ofList (graph.modules.toList.map fun m => (m.label,m.path))
  let mut declarations := #[]
  for (label,group) in groups do
    let path := paths.getD label label
    let locate := fun (line : Source.Line) => {line with file := some path}
    for d in group do
      let name := d.procedure.bind fun proc => authoredNames[proc.name]?.map Prod.snd
      declarations := declarations.push {d with sourceName? := name, header := locate d.header, body := d.body.map locate}
  return ⟨{file := some entry.path, declarations}, authoredNames⟩

def lowerModule (p : Frontend) : Except String Source.Module := do
  return (← p.lowerLinked).unit

end Frontend
end Vive.Surface
