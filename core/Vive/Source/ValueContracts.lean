-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Source.FileNames
import Vive.Source.Module.FrameImports
import Vive.Surface.Declarations
import Vive.Surface.Frontend

namespace Vive.Source

open Vive.Surface (ModuleGraph)

/-- Project used word/view frames into the caller's value language. Types are
    qualified by the caller, while calls still target the provider's own body. -/
def valueCalls (graph : ModuleGraph) : ModuleGraph × Std.HashMap String String := Id.run do
  let names := Surface.Resolve.Names.collect graph
  let direct := Analysis.toMapArray graph.modules[0]!.parsed.imports fun i => (i.path.text,i.alias.text)
  let mut targets := {}
  let mut modules := #[]
  for unit in graph.modules do
    let m := unit.parsed
    let owner := m.name.text
    let id := fun n => names.canonical owner n false
    let mut decls := m.declarations
    let mixed := graph.frames.contains owner
    if owner != graph.root && (mixed || direct.contains owner) then
      -- The imported file already emits these bodies. Use the ordinary
      -- qualifier for a public value so file binding selects its worker.
      let scope := (direct[owner]?).elim (FileNames.modulePrefix owner) (· ++ ".")
      for d in decls do
        if (d.value matches .function ..) && (mixed || d.isPublic) then
          targets := targets.insert (id d.name.text) (scope ++ d.name.text)
    let imports := names.modules[owner]!.imports
    for n in Std.HashSet.ofList m.calledValues do
      let (origin,member) := match n.splitOn "." with
        | [alias,member] => (imports.getD alias "",member)
        | _ => (owner,n)
      let some frame := graph.frames[origin]? | continue
      let some d := frame.unit.declarations.find? (·.procedure.any (·.name == member)) | continue
      if origin != owner && d.isPrivate then continue
      let some f := Surface.valueSignature? d | continue
      let f := {f with name := {f.name with text := n},isPublic := false}
      decls := decls.push f
      let target := if origin == graph.root || !frame.ordinary then member
                    else FileNames.modulePrefix origin ++ member
      targets := targets.insert (id n) target
    modules := modules.push {unit with parsed := {m with declarations := decls}}
  return ({graph with modules},targets)

/-- Keep a lexical implementation when its frame needs storage private
    to this compilation unit. Its caller can construct and open the
    owning value without gaining access to another file's private layout. -/
def sharedTargets (p : Surface.Frontend) (targets : Std.HashMap String String) :=
  let types := p.checked.types
  if types.privateCarriers.isEmpty then targets else
    targets.filter fun name _ => !(types.signatures[name]?).any fun sig =>
      types.privateCarriers.contains sig.result.spelling ||
        sig.params.any fun (_,t) => types.privateCarriers.contains t.spelling

/-- Lower value bodies beside the same pending declarations used to
    select imports from the provider catalog. -/
def lowerFrameValues (graph : ModuleGraph) (places : Surface.Frame.Pending) (provider : Option Surface.Provider.Catalog) :
    Except String (String × Surface.Frame.Pending × Option Surface.Frontend) := do
  unless graph.checksValues do
    return (graph.root,places,none)
  let (linked,targets) := valueCalls graph
  let p ← Surface.Frontend.admit linked provider
  unless graph.hasValueFunctions do return (graph.root,places,none)
  let values ← p.lowerLinked (sharedTargets p targets)
  let unit := {places.unit with declarations := places.unit.declarations ++ values.unit.declarations}
  return (graph.root,{places with unit},some p)

def frameGraph (graph : ModuleGraph) (provider : Option Surface.Provider.Catalog := none) :=
  lowerFrameValues graph (frameRoot graph) provider

def frameWithValues (path source : String) (file : Option String) :
    Except String (String × Surface.Frame.Pending × Option Surface.Frontend) := do
  let ⟨values,places⟩ ← Surface.readModuleParts path source file
  let places := {places with sourceModule := if places.ordinary then some values.name.text else none}
  let graph := ModuleGraph.single path source values
  frameGraph {graph with frames := graph.frames.insert graph.root places}

end Vive.Source
