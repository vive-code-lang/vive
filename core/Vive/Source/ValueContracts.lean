-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import Vive.Surface.Declarations
import Vive.Surface.Frontend

namespace Vive.Source

open Vive.Surface (ModuleGraph ParsedModule)

/-- A scalar-only unit has no pending bodies, but its imports still supply
    physical procedures to this file. -/
private def importHeaders (path : String) (u : ParsedModule) : Surface.Frame.Pending :=
  let declarations := u.imports.map fun i =>
    {header := ⟨i.path.line,["import",i.path.text,"as",i.alias.text],some path,i.path.column⟩ : Declaration}
  {unit := {file := some path,declarations}, ordinary := true,sourceModule := some u.name.text}

/-- Project used word/view frames into the caller's value language. Types are
    qualified by the caller, while calls still target the provider's own body. -/
def valueCalls (graph : ModuleGraph) : ModuleGraph × Std.HashMap String String := Id.run do
  let names := Surface.Resolve.Names.collect graph
  let direct := Std.HashMap.ofList (graph.modules[0]!.parsed.imports.toList.map fun i => (i.path.text,i.alias.text))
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

def frameRoot (graph : ModuleGraph) : Surface.Frame.Pending :=
  let root := graph.modules[0]!
  graph.frames.getD graph.root (importHeaders root.path root.parsed)

def hasValueFunctions (graph : ModuleGraph) : Bool :=
  graph.modules[0]!.parsed.declarations.any (·.value matches .function .. | .projection ..)

/-- Keep a lexical implementation when its frame needs storage private
    to this compilation unit. Its caller can construct and open the
    owning value without gaining access to another file's private layout. -/
def sharedTargets (p : Surface.Frontend) (targets : Std.HashMap String String) :=
  let types := p.checked.types
  if types.privateCarriers.isEmpty then targets else
    targets.filter fun name _ => !(types.signatures[name]?).any fun sig =>
      types.privateCarriers.contains sig.result.spelling ||
        sig.params.any fun (_,t) => types.privateCarriers.contains t.spelling

def frameGraph (graph : ModuleGraph) (provider : Option Surface.Provider.Catalog := none) :
    Except String (String × Surface.Frame.Pending × Option Surface.Frontend) := do
  let places := frameRoot graph
  unless hasValueFunctions graph do
    return (graph.root,places,none)
  let (graph,targets) := valueCalls graph
  let p ← Surface.Frontend.admit graph provider
  let values ← p.lowerLinked (sharedTargets p targets)
  let unit := {places.unit with declarations := places.unit.declarations ++ values.unit.declarations}
  return (graph.root,{places with unit},some p)

def frameWithValues (path source : String) (file : Option String) :
    Except String (String × Surface.Frame.Pending × Option Surface.Frontend) := do
  let ⟨values,places⟩ ← Surface.readModuleParts path source file
  let places := {places with sourceModule := if places.ordinary then some values.name.text else none}
  let graph := ModuleGraph.single path source values
  frameGraph {graph with frames := graph.frames.insert graph.root places}

end Vive.Source
