-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve
import Vive.Surface.Profiles.ScopedPatterns
import Vive.Surface.Profiles.FailureScopes
import Vive.Surface.Pipeline
import Vive.Surface.Operations
import Vive.Surface.Provider.Json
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

/-- File-backed and in-memory modules take the same path to a checked program.
    File I/O and decoding a checked Core provider are handled by the caller. -/
def admit (graph : ModuleGraph) (provider : Option Provider.Catalog := none) (options : Options := {}) : Except String Frontend := do
  let provider := provider.map fun c => {c with access := Provider.Access.ofJson options.providerOptions}
  let units := graph.modules.map fun u => (u.label,u.parsed)
  let entry := graph.modules[0]!
  let lexical := Profiles.Graph.ofModules units
  let failureScopes ← Profiles.FailureScopes.admitGraph lexical options.profile options.features
  for dep in graph.modules.extract 1 graph.modules.size do
    Operations.checkImport dep.label dep.parsed
  let operationOptions := Operations.Options.ofWire options.features options.providerOptions
  let ops ← Operations.checkModule entry.label entry.parsed provider operationOptions
  if let some operations := ops then
    let pipeline : Pipeline := {units, checked := {types := {},functions := #[]}, providers := {}, ownership := #[]}
    return {toPipeline := pipeline, graph, linked := default, provider, operations := some operations}
  let mode := if options.profile == some "control" then
    Profiles.Mode.control ((options.providerOptions.getObjValAs? Bool "experimentalByteViews").toOption.getD false)
    else .normal
  let ordinaryLimit ← match lexical.admit mode with
    | .ok limit => pure limit
    | .error why => do
      -- A private product's declared calling convention precedes profile errors
      -- in its source module. Reuse the same declarations and signature check.
      for (path,m) in units do
        unless m.declarations.any (·.value matches .record _) &&
            m.declarations.any (·.value matches .resource _) do continue
        Ownership.Signatures.admit (Ownership.declarationTypes m) #[(path,m)]
      throw why
  for dep in graph.modules.extract 1 graph.modules.size do
    Operations.checkDutyImport dep.label dep.parsed
  -- Global lexical admission is unchanged. Its count restriction belongs to
  -- functions containing count syntax, while marked failure limits stay global.
  let ownerLimit := if failureScopes.singleCountOwner then 1 else 4
  let countOwnerLimit := if ordinaryLimit < 4 then some ordinaryLimit else none
  let expanded ← graph.modules.mapM fun unit => do
    return {unit with parsed := ← Operations.expandProjections unit.label unit.parsed provider operationOptions}
  let linked ← linkGraph {graph with modules := expanded} provider.isSome
  let requests := (options.features.getObjValAs? (Array String) "single_owner_functions").toOption.getD #[]
  let mut singleOwner := if failureScopes.mixedFunctions.isEmpty then {} else
    Std.HashSet.ofList (linked.origins.toList.filterMap fun (name,origin) =>
      if failureScopes.mixedFunctions.contains (origin.moduleName,origin.name) then some name else none)
  for name in requests do
    let n := linked.publicNames.getD name name
    unless linked.origins.contains n do failAt entry.label entry.parsed.name.toSite "S_RESOURCE" s!"unknown single-owner function '{name}'"
    singleOwner := singleOwner.insert n
  let context : TypeEnv := {contextualPositions := mode == .normal && options.profile != some "scalar-0/internal-byte-views"}
  let pipeline <- Pipeline.checkUnits linked.units context provider linked.publicDeclarations {} ownerLimit singleOwner failureScopes countOwnerLimit
  let mut linked := linked
  for f in pipeline.checked.functions do
    if let some origin := f.templateOrigin then
      let some authored := linked.origins[origin.declaration]? | throw s!"missing template origin for {origin.declaration}"
      linked := {linked with origins := linked.origins.insert f.decl.name.text {authored with public := false}}
  Profiles.ScopedPatterns.check linked.units pipeline.checked graph.root pipeline.providers
  let terminalTails ← if failureScopes.terminalSharing then
    some <$> Ownership.TerminalTails.plan pipeline.checked pipeline.ownership entry else pure none
  return {toPipeline := pipeline, graph, linked, provider, failureScopes, terminalTails}

/-- The defining file and spelling of procedures renamed during lexical linking. -/
abbrev AuthoredNames := Std.HashMap String (String × String)

structure LinkedModule where
  unit : Source.Module
  authoredNames : AuthoredNames

def lowerLinked (p : Frontend) : Except String LinkedModule := do
  let graph := p.graph
  let entry := graph.modules[0]!
  let linked := p.linked
  let mut used : Std.HashSet String := {}
  for (name,origin) in linked.origins do
    if origin.moduleName == graph.root then used := used.insert name
  let mut authoredNames : AuthoredNames := {}
  let mut layouts := {}
  let mut serial := 0
  for f in p.checked.functions do
    let name := f.decl.name.text
    let some origin := linked.origins[name]? | throw s!"unknown source origin for '{name}'"
    let mut symbol := name
    let localMember := origin.moduleName == graph.root
    if !localMember then
      repeat
        symbol := s!"surface_link_{serial}"
        serial := serial+1
        unless used.contains symbol do break
      used := used.insert symbol
    if !localMember || symbol != origin.name then
      authoredNames := authoredNames.insert symbol (origin.path, origin.name)
    layouts := layouts.insert name (defaultLayout p.checked.types f symbol (!(localMember && origin.public)))
  let groups ← p.lowerUnits layouts
  let paths := Std.HashMap.ofList (graph.modules.toList.map fun m => (m.label,m.path))
  let mut declarations := #[]
  for (label,group) in groups do
    let path := paths.getD label label
    let locate := fun (line : Source.Line) => {line with file := some path}
    for d in group do declarations := declarations.push {d with header := locate d.header, body := d.body.map locate}
  return ⟨{file := some entry.path, declarations}, authoredNames⟩

def lowerModule (p : Frontend) : Except String Source.Module := do
  return (← p.lowerLinked).unit

end Frontend
end Vive.Surface
