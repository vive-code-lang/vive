-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve.Contracts

namespace Vive.Surface

/-- Original spelling, source coordinates and visibility remain available after names
    have been qualified across module boundaries. -/
structure Origin where
  moduleName : String
  name : String
  path : String
  label : String
  public : Bool
  deriving Inhabited, Repr

structure Linked where
  units : Array (String × ParsedModule) := #[]
  publicNames : Std.HashMap String String := {}
  origins : Std.HashMap String Origin := {}
  publicDeclarations : Std.HashSet String := {}
  deriving Inhabited

def linkGraph (graph : ModuleGraph) (hasLibrary := true) : Except String Linked := do
  let names := Resolve.Names.collect graph
  let root := names.modules.get! graph.root
  let linked := names.qualifiedTypes
  if linked && !hasLibrary then
    let external := graph.modules.find? fun u => u.parsed.declarations.any fun d =>
      match d.value with
      | .resource _ => true
      | .function f => (f.body matches .signature | .provider ..)
      | _ => false
    if let some u := external then
      for v in graph.modules do
        if let some fw := v.parsed.declarations.find? (fun d => d.value matches .function {body := .forwarding .., ..}) then
          failAt v.label fw.name.toSite "S_UNSUPPORTED" "forwarding resource modules require an explicit checked Core library"
      -- The provider checker diagnoses prototype-only interfaces from their
      -- resolved types. An opaque resource needs a provider even without one.
      if let some owner := u.parsed.declarations.find? (fun d => d.value matches .resource _) then
        failAt u.label owner.name.toSite "S_LIBRARY" "resource modules require an explicit checked Core library"
  unless root.unit.parsed.declarations.any (fun d => d.value matches .function _ | .projection ..) do
    root.problem root.unit.parsed.name "S_ENTRY" "entry module has no function"
  let mut result : Linked := {}
  let mut all : Resolve.Declarations := {}
  let mut forwards := #[]
  for u in graph.modules do
    let m := u.parsed
    let owner := names.modules.get! m.name.text
    let mut decls := #[]
    for d in m.declarations do
      let renamed ← if linked then Resolve.declaration names owner d else pure d
      if let .function {body := .forwarding t _, ..} := renamed.value then
        unless linked do owner.problem t "S_FORWARD" "forwarding requires an imported public function"
        forwards := forwards.push renamed.name.text
      let members := match d.value with | .projection ms _ => ms | _ => #[d.name]
      for n in members do
        let symbol := names.canonical m.name.text n.text (Resolve.isType d.value)
        let o : Origin := ⟨m.name.text,n.text,u.path,u.label,d.isPublic⟩
        result := {result with origins := result.origins.insert symbol o}
        if d.isPublic then
          result := {result with publicDeclarations := result.publicDeclarations.insert symbol}
          if m.name.text == graph.root && !Resolve.isType d.value then
            result := {result with publicNames := result.publicNames.insert n.text symbol}
        if linked then all := all.insert symbol ⟨renamed,owner⟩
      decls := decls.push renamed
    result := {result with units := result.units.push (u.label,{m with declarations := decls})}
  if !linked then return result
  for (_,m) in result.units do
    let s := names.modules.get! m.name.text
    for d in m.declarations do Resolve.checkContract all s d
  let mut expanded : Resolve.ForwardState := {}
  unless forwards.isEmpty do
    let facts := Profiles.Graph.ofModules result.units
    let mutableBytes := facts.units.any fun u => u.functions.any fun f =>
      (u.roots "Bytes" f).any (·.mode == .edit)
    let hasCount := (facts.site? (·.facts.count)).isSome
    let ctx : Resolve.Forwards := ⟨all,mutableBytes,hasCount⟩
    for name in forwards do
      let (_,next) ← (ctx.resolve name).run expanded
      expanded := next
  let units := result.units.map fun (path,m) =>
    let ds := m.declarations.map fun d =>
      let d := if let some f := expanded.resolved[d.name.text]? then {d with value := .function f} else d
      if (d.value matches .function _) && m.name.text != graph.root then {d with isPublic := false} else d
    (path,{m with declarations := ds})
  return {result with units}

end Vive.Surface
