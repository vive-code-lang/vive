-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Core
import Vive.Surface.Package.Materialize
import Vive.Source.Module
import Vive.Surface.Provider.Model
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Package.CheckedSources
import Vive.Surface.Package.LocalUnits
import Vive.Surface.Package.Publication
import Vive.Surface.Pipeline
import Vive.Surface.Frame.Module

namespace Vive.Surface.Package
open Lean

structure ModuleSpec where
  name : String
  «interface» : Option String := none
  core : Option (List String) := none
  surface : Option (List String) := none
  deriving FromJson

private def readFile (overlay : Std.HashMap String String) (root : System.FilePath) (identity file : String) : IO (String × String) := do
  let path := root / file
  let canonical ← ModuleGraph.overlayPath path
  unless canonical.toString.startsWith (root.toString ++ "/") do
    throw (IO.userError s!"{path}: source lies outside package {identity}")
  let contents ← (overlay[canonical.toString]?).elim (IO.FS.readFile canonical) pure
  return (canonical.toString,contents)

/-- Parse each manifest unit once, with the authority of its declaring module. Both
    the lexical and canonical file names enter the incremental cache's input set. -/
def inputFiles (root : System.FilePath) (identity : String) (ordinary : List String)
    (specs : List ModuleSpec) (external : List Json) (choices : Source.Implementations := {})
    (overlay : Std.HashMap String String := {}) : IO Inputs := do
  let root ← IO.FS.realPath root
  let mut names : Std.HashSet String := {}
  let mut disks := Std.HashSet.ofList ordinary
  let mut modules := #[]
  let mut units := #[]
  let mut paths := #[]
  let mut scope : Scope := {}
  for ext in external do scope := scope.add (← IO.ofExcept (Interface.fromApi ext)) false
  let mut frameCalls : Std.HashMap String Frame.Callable := {}
  let mut physical : Std.HashMap String (String × String) := {}
  let mut sources := []
  for spec in specs do
    for disk in spec.core.getD [] do
      let src ← readFile overlay root identity disk
      physical := physical.insert disk src
      sources := src :: sources
  let headers ← Source.declarationHeaders sources choices
  for spec in specs do
    if names.contains spec.name then throw (IO.userError s!"{identity}: duplicate module {spec.name}")
    names := names.insert spec.name
    let mut m : Interface := {package := identity,name := spec.name,path := "vive.toml"}
    if let some filename := spec.interface then
      let (path,src) ← readFile overlay root identity filename
      paths := paths.push (root / filename).toString |>.push path
      let unit ← IO.ofExcept (parseModule filename src .interface)
      m ← IO.ofExcept ({m with path := filename}.collect unit filename false)
    for (isSurface,files) in [(false,spec.core.getD []),(true,spec.surface.getD [])] do
      for filename in files do
        if disks.contains filename then throw (IO.userError s!"{identity}: duplicate source {filename}")
        disks := disks.insert filename
        let (path,src) ← if isSurface then readFile overlay root identity filename else pure physical[filename]!
        paths := paths.push (root / filename).toString |>.push path
        if isSurface && Frame.isModule src then
          let ⟨values,frame⟩ ← IO.ofExcept (readModuleParts filename src (some path) .implementation)
          let name := values.name.text
          let parsed := if values.declarations.isEmpty then none else some values
          if parsed.isSome then m ← IO.ofExcept (m.collect values filename true src)
          unless name == spec.name do throw <| IO.userError s!"{filename}: expected module {spec.name}, found {name}"
          let env ← IO.ofExcept (Source.FrameInterface.ofModule frame.unit true)
          m := (coreNames m filename env.calls).1
          for (n,c) in env.calls.own do frameCalls := frameCalls.insert (memberName identity name n) c
          for d in frame.unit.declarations do
            if let some n := Frame.TypeNames.declared? d then
              let sym := if frame.ordinary then memberName identity name n else n
              m := {m with nominals := m.nominals.insert n sym}
          units := units.push ⟨filename,spec.name,src,parsed,frame,[]⟩
        else if isSurface then
          let unit ← IO.ofExcept (parseModule filename src .implementation)
          m ← IO.ofExcept (m.collect unit filename true src)
          units := units.push ⟨filename,spec.name,src,unit,none,[]⟩
        else
          let calls := headers[path]!
          let (owner,defs) := coreNames m filename calls
          for (n,c) in calls.own do frameCalls := frameCalls.insert (memberName identity m.name n) c
          m := owner
          units := units.push ⟨filename,spec.name,src,none,none,defs⟩
    let finalizers := Std.HashSet.ofList (m.types.toList.filterMap fun (_,d) =>
      match d.value with | .resource (some f) => if d.isPublic then some f.text else none | _ => none)
    if !finalizers.isEmpty then
      for file in units do
        if file.module != m.name then continue
        let some src := file.parsed | continue
        for d in src.declarations do
          unless finalizers.contains d.name.text && !m.members.contains d.name.text do continue
          let .function f := d.value | continue
          let some result := f.result | IO.ofExcept (failAt file.disk d.name.toSite "S_SIGNATURE" "resource finalizer needs a result contract")
          m ← IO.ofExcept <| m.insertMember ⟨d.name,false,f.params,result,f.effects.getD #[],f.exits⟩
          m := {m with privateFinalizers := m.privateFinalizers.push d.name.text}
    for (name,_) in m.schemes do
      if m.members.contains name || m.types.contains name || m.core.contains name || m.forwards.contains name then
        throw (IO.userError s!"{spec.name}: duplicate shared scheme declaration {name}")
    modules := modules.push m
    scope := scope.add m true
  let (closed,publicModules) ← IO.ofExcept (closeExports scope modules)
  return ⟨closed,publicModules,units,paths,frameCalls⟩

/-- Keep the expanded headers and lexical names. Imported and private
    table declarations distinguish indexed calls from view loads. -/
structure FramedText where
  text : String
  headers : Std.HashMap Nat Frame.Logical.Header
  names : Source.FileNames
  tables : Frame.Tables
  owner? : Option Names := none
  expansion : Option Frame.Expansion := none

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) (imports : Frame.Tables) (owner? : Option Names := none) : FramedText :=
  let tables := imports.insertMany prepared.scope.tables.toList
  let types := owner?.elim scope.types fun ctx => scope.types.insertMany ctx.typeNames
  ⟨(prepared.expansion.map (·.source)).getD src, prepared.headers, {scope with types},
    tables.insertMany prepared.privateTables.toList,owner?,prepared.expansion⟩

structure Prepared where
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

/-- Resolve the source spelling with the same lexical aliases and visibility
    used to link the emitted call. One signature table serves every file. -/
def Prepared.frameScope (p : Prepared) (ctx : Names) (peers calls : Frame.Callables) : Frame.Callables :=
  let signatures := p.signatures
  let resolve := fun n => do
    let target ← (ctx.resolve (textToken n)).toOption
    signatures[target.text]? <|> peers.find? target.text
  let hidden := fun n => (ctx.hiddenProcedure? n).map fun (path,site) =>
    ({number := site.line,column := site.column,file := some path,content := .text []} : Source.Line)
  {calls.withResolver resolve hidden with nominals := ctx.typeNames}

def prepare (inputs : Inputs) (provider : Option Provider.Catalog) (retainSyntax := false)
    (dependencies : Frame.Callables := {}) : Result Prepared := do
  let mut used : Std.HashSet String := {}
  for m in inputs.modules do
    for (_,alias) in m.imports do used := used.insert (← inputs.scope.module? alias).origin
  let imported ← ImportedTypes.load inputs.scope
  let localNames := inputs.localModules
  let required ← RequiredUnits.load inputs.scope localNames
  let sources ← LocalUnits.load inputs imported.env dependencies required.units
  let checked ← CheckedSources.read inputs.scope sources.sources imported provider required.names
  let env := checked.env
  let mut infos := sources.infos
  let mut claims := sources.claims
  let physical ← PhysicalMembers.load env inputs.scope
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
  let published := Publication.build env inputs.modules
  let files ← materialize inputs env checked.pipeline required sources.privateNames sources.targets physical published.sealed retainSyntax
  return {
    index? := files.index?
    scope := inputs.scope, infos, coreText, privateNames := sources.privateNames, frames := physicalSources
    signatures := files.signatures, compiled := files.compiled
    logical := published.logical, rules := rules.toList, paths := inputs.paths, uses := imports.map ("module/" ++ ·)
  }

end Vive.Surface.Package
