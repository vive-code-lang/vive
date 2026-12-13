-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Prepared
import Vive.Surface.Package.Materialize
import Vive.Surface.Provider.Model
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Package.CheckedSources
import Vive.Surface.Package.LocalUnits
import Vive.Surface.Package.Publication
import Vive.Surface.Pipeline
import Vive.Surface.Frame.Module

namespace Vive.Surface.Package
open Lean

structure FrameDirectory where
  find? : String → Option Frame.Callable

def Prepared.frameDirectory (p : Prepared) (peers : Frame.Callables) : FrameDirectory :=
  let signatures := p.signatures
  ⟨fun target => signatures[target]? <|> peers.find? target⟩

/-- Resolve the source spelling with the same lexical aliases and visibility
    used to link the emitted call. -/
def FrameDirectory.frameScope (directory : FrameDirectory) (ctx : Names) (calls : Frame.Callables) : Frame.Callables :=
  let symbol? := fun n => ((ctx.resolve (textToken n)).toOption).map (·.text)
  let resolve := fun n => (symbol? n).bind directory.find?
  let hidden := fun n => (ctx.hiddenProcedure? n).map fun (path,site) =>
    ({number := site.line,column := site.column,file := some path,content := .text []} : Source.Line)
  let members := Thunk.mk fun _ => Id.run do
    let add := fun (names : Frame.MemberNames) (owner : Interface) (qualifier : String) =>
      owner.core.fold (fun acc n symbol =>
        match directory.find? symbol with
        | some c => acc.add (qualifier ++ n) c
        | none => acc) names
    let mut names := add {} ctx.owner ""
    for (alias,mod) in ctx.owner.imports do
      if let .ok owner := ctx.scope.module? mod then
        names := add names owner (alias ++ ".")
    return names
  let qualifier := fun n => n == ctx.owner.name || ctx.owner.imports.contains n
  let types := Thunk.mk fun _ => Id.run do
    let add := fun (out : Std.HashMap String String) (owner : Interface) (q : String) =>
      owner.nominals.fold (fun acc name symbol =>
        if symbol == memberName owner.package owner.name name then acc.insert symbol (q ++ name) else acc) out
    let mut names := add {} ctx.owner ""
    for (alias,mod) in ctx.owner.imports do
      if let .ok owner := ctx.scope.module? mod then names := add names owner (alias ++ ".")
    return names
  {calls with package := some ⟨resolve,hidden,members,qualifier,fun name => types.get[name]?⟩,
              nominals := calls.nominals.insertMany ctx.typeNames}

/-- The original typed declarations before frame materialization and value lowering. -/
structure LocalDeclarations where
  required : RequiredUnits
  sources : LocalUnits
  checked : CheckedSources
  physical : PhysicalMembers

def Inputs.declarations (inputs : Inputs) (provider : Option Provider.Catalog)
    (dependencies : Frame.Callables) : Result LocalDeclarations := do
  let imported ← ImportedTypes.load inputs.scope
  let required ← RequiredUnits.load inputs.scope inputs.localModules inputs.occupied
  let sources ← LocalUnits.load inputs imported.env dependencies required.units
  let checked ← CheckedSources.read inputs.scope sources.sources imported provider required.names
  let physical ← PhysicalMembers.load imported.env.signatures checked.env inputs.scope
  return ⟨required,sources,checked,physical⟩

def prepare (inputs : Inputs) (provider : Option Provider.Catalog) (retainSyntax := false)
    (dependencies : Frame.Callables := {}) : Result Prepared := do
  let mut used : Std.HashSet String := {}
  for m in inputs.modules do
    for (_,alias) in m.imports do used := used.insert (← inputs.scope.module? alias).origin
  let ⟨required,sources,checked,physical⟩ ← inputs.declarations provider dependencies
  let localNames := inputs.localModules
  let env := checked.env
  sources.prototypes.forM (Prototype.check inputs.scope env)
  let mut infos := sources.infos
  let mut claims := sources.claims
  let layouts := physical.layouts
  let mut coreText := #[]
  let mut physicalSources : Std.HashMap String Frame.Pending := {}
  for unit in inputs.units do
    if unit.parsed.isSome && unit.framed.isNone then continue
    let m ← inputs.scope.module? unit.module
    let (text,info,defs,imports) ← match unit.framed with
      | some unitFrame => do
        let (frame,info,defs,imports) ← framedSource inputs.scope m layouts unit.disk unitFrame.unit
        physicalSources := physicalSources.insert frame.file.get! {unitFrame with unit := frame}
        pure (unit.contents,info,defs,imports)
      | none => coreSource inputs.scope m layouts unit.disk unit.contents unit.definitions
    for (n,line) in defs do claims ← claim claims m n unit.disk line
    for key in imports do used := used.insert key
    infos := infos.push info
    coreText := coreText.push (unit.disk,text)
  for m in inputs.modules do
    for n in m.order do
      unless claims.contains (memberName m.package m.name n) do
        throw s!"{m.path}:{m.members[n]!.name.line}: {m.name}.{n}: missing implementation"
  let imports := used.toList.filter (!localNames.contains ·)
  let mut rules := #[]
  for k in localNames.union (Std.HashSet.ofList imports) do
    let m := inputs.scope.modules[k]!
    for n in m.order do
      if let some abi := layouts[memberName m.package m.name n]? then rules := rules.push abi.contract
  let published := Publication.build inputs.scope env inputs.modules
  let files ← materialize inputs env checked.pipeline required sources.privateNames sources.targets physical published.sealed retainSyntax
  return {
    index? := files.index?
    scope := inputs.scope, infos, coreText, privateNames := sources.privateNames, frames := physicalSources
    signatures := files.signatures, compiled := files.compiled
    logical := published.logical, rules := rules.toList, paths := inputs.paths, uses := imports.map ("module/" ++ ·)
  }

end Vive.Surface.Package
