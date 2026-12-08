-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Core
import Vive.Surface.Package.Materialize
import Vive.Surface.Package.Manifest
import Vive.Surface.Provider.Model
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Package.CheckedSources
import Vive.Surface.Package.LocalUnits
import Vive.Surface.Package.Publication
import Vive.Surface.Pipeline
import Vive.Surface.Frame.Module

namespace Vive.Surface.Package
open Lean

/-- Keep the expanded headers and lexical names. Imported and private
    table declarations distinguish indexed calls from view loads. -/
structure FramedText where
  text : String
  headers : Std.HashMap Nat Frame.Logical.Header
  names : Source.FileNames
  tables : Frame.Tables
  owner? : Option Names := none
  expansion : Option Frame.Expansion := none
  bodyInputs? : Option (Source.FrameInterface × Source.FrameSource) := none

def FramedText.sites (s : FramedText) : Array Frame.RowOrigin :=
  (s.expansion.map (·.sites)).getD #[]

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) (imports : Frame.Tables) (owner? : Option Names := none) : FramedText :=
  let tables := imports.insertMany prepared.scope.tables.toList
  let types := owner?.elim scope.types fun ctx => scope.types.insertMany ctx.typeNames
  let types := types.insertMany prepared.localNames.types
  ⟨(prepared.expansion.map (·.source)).getD src, prepared.headers, {scope with types},
    tables.insertMany prepared.privateTables.toList,owner?,prepared.expansion,none⟩

abbrev Templates := List (String × Frame.DeclarationFamily)

structure Prepared where
  localAliases : Array Source.LocalNames.Alias := #[]
  templates : Templates := []
  direct : Std.HashMap String FramedText := {}
  lexical : Std.HashMap String Source.FrameInterface := {}
  index? : Option SourceIndex := none
  scope : Scope := {}
  infos : Array SourceInfo := #[]
  coreText : Array (String × String) := #[]
  frames : Std.HashMap String Frame.Pending := {}
  signatures : Std.HashMap String Frame.Callable := {}
  privateNames : Std.HashMap String (Std.HashMap String String) := {}
  compiled : Std.HashMap String Source.Module := {}
  logical : Json := Json.mkObj []
  uses : List String := []
  rules : List Vive.Compiler.Package.CallContract := []
  paths : Array String := #[]

structure FrameDirectory where
  find? : String → Option Frame.Callable
  providers : Thunk (Std.HashMap String (List (String × String)))

/-- Sibling archives can offer different receiver names for one declaration.
    Index them once per package, then qualify them in each file's scope. -/
def Prepared.frameDirectory (p : Prepared) (peers : Frame.Callables) : FrameDirectory :=
  let signatures := p.signatures
  let find? := fun target => signatures[target]? <|> peers.find? target
  let providers := Thunk.mk fun _ => Id.run do
    let mut providers : Std.HashMap String (List (String × String)) := {}
    for (key,group) in peers.members do
      if let .provider method := key then
        for (symbol,origin) in group.names do
          providers := providers.insert symbol ((method,origin) :: providers.getD symbol [])
    return providers
  ⟨find?, providers⟩

/-- Resolve the source spelling with the same lexical aliases and visibility
    used to link the emitted call. -/
def FrameDirectory.frameScope (directory : FrameDirectory) (ctx : Names) (calls : Frame.Callables) : Frame.Callables :=
  let symbol? := fun n => ((ctx.resolve (textToken n)).toOption).map (·.text)
  let resolve := fun n => (symbol? n).bind directory.find?
  let hidden := fun n => (ctx.hiddenProcedure? n).map fun (path,site) =>
    ({number := site.line,column := site.column,file := some path,content := .text []} : Source.Line)
  let members := Thunk.mk fun _ => Id.run do
    let providers := directory.providers.get
    let add := fun (names : Frame.MemberNames) (owner : Interface) (qualifier : String) =>
      owner.core.fold (fun acc n symbol =>
        match directory.find? symbol with
        | some c =>
          let name := qualifier ++ n
          (providers.getD symbol []).foldl (fun acc (method,origin) =>
            if c.frame.providerMethod? == some method then acc
            else acc.addProvider method name origin) (Frame.MemberNames.add acc name c)
        | none => acc) names
    let mut names := add {} ctx.owner ""
    for (alias,mod) in ctx.owner.imports do
      if let .ok owner := ctx.scope.module? mod then
        names := add names owner (alias ++ ".")
    return names
  let qualifier := fun n => n == ctx.owner.name || ctx.owner.imports.contains n
  {calls with package := some ⟨resolve,hidden,members,qualifier,symbol?⟩, nominals := ctx.typeNames}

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
