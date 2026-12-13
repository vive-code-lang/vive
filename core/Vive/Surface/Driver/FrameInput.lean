-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Entries
import Vive.Compiler.Load
import Vive.Source.Signature.Render
import Vive.Surface.Driver.Origins
import Vive.Surface.Driver.Module

namespace Vive.Surface.Driver
open Lean _root_.System

namespace FrameRequest

/-- Names visible from the exported root, before specialization. -/
structure Physical where
  root : Source.Module
  entries : Source.Module
  locals : Std.HashMap String Core.Proc
  imported : Std.HashSet String
  /-- Plain procedure text cannot carry the root's lexical authority or binding metadata. -/
  retainSource : Bool

def Physical.occupied (m : Physical) (name : String) : Bool :=
  m.locals.contains name || m.imported.contains name

/-- Include published aliases when selecting a header. Keep the source graph
    used for admission free of synthetic copies of imported implementations. -/
private def withAliases (source : Source.Module) (aliases : Array Source.Declaration) : Source.Module :=
  if aliases.isEmpty then source else {source with declarations := source.declarations ++ aliases}

structure Input where
  name : String
  root : Source.Module
  dependencies : List Source.Module
  files : Source.Files
  providers : List String
  checked : Core.Checked
  entries : Thunk Source.Module
  physical : Thunk Physical

/-- Capture physical file imports through the same loader as Core and package clients. -/
def capture (path : FilePath) (source : String) (r : Json) :
    IO (Source.Files × List String) := do
  let entry ← ModuleGraph.overlayPath ((← IO.currentDir) / path)
  let buffers ← providerBuffers entry (← IO.ofExcept (Authoring.fileOverrides r))
  let supplied := (entry.toString,source) :: buffers.toList
  let providers ← ModuleGraph.providerPaths (← IO.ofExcept (providerFiles r)) buffers
  let files ← Source.loadEntry entry supplied providers
  let selected := ((files.dependencies.getD entry.toString []).take providers.length).reverse
  return (files,selected)

/-- The caller's lexical name and the checked worker can differ. -/
def Input.symbol (i : Input) (name : String) :=
  let root := Compiler.Entries.published i.files i.root.file.get!
  let key := Source.Targets.name name
  match root[key]? with
  | some target => if name == key then target else target ++ name.drop key.length
  | none => name

private def publishedHeaders (files : Source.Files) (file : String) (deps : List Source.Module)
    (program : Core.Program) : Array (Source.Declaration × Core.Proc) := Id.run do
  if deps.isEmpty then return #[]
  let names := (Compiler.Entries.published files file).toList.filter fun (n,id) => n != id
  if names.isEmpty then return #[]
  let heads := Std.HashMap.ofList <| deps.flatMap fun m => m.declarations.toList.filterMap fun d =>
    d.procedure.map fun p => (Source.Targets.name p.name,d)
  let procs := Std.HashMap.ofList (program.procs.map fun p => (p.name,p))
  return ((names.mergeSort (·.1 ≤ ·.1)).filterMap fun (n,id) => do
    let d ← heads[id]?
    let p ← procs[id]?
    guard (!p.isPrivate)
    let declared := d.procedure.get!.name
    return (d.renameProcedure (n ++ declared.drop id.length),p)).toArray

/-- Export input access modes and the loans inferred from logical
    roles before specializing any generic declarations. -/
private def physicalModule (root : Source.Module) (program : Core.Program)
    (extra : Array (Source.Declaration × Core.Proc)) : Physical := Id.run do
  let origin := root.file.getD ""
  let mut locals : Std.HashMap String Core.Proc := {}
  let mut imported : Std.HashSet String := {}
  let mut retainSource := program.records.any (·.peer == some origin)
  let mut members := false
  for p in program.procs do
    if p.origin == origin then
      locals := locals.insert p.name p
      if p.interfaceMember.isSome then members := true
      if p.isPrivate && p.args.any (Identifier.privateName ·.name) then retainSource := true
    else if !p.isPrivate then imported := imported.insert p.name
    else if p.peer? == some origin then retainSource := true
  -- A plain method omits the interface identity required by generic
  -- implementations and indirect calls through a dynamic receiver.
  if members then
    retainSource := retainSource || program.bindings.any (fun b => b.origin == origin && !b.params.isEmpty) ||
      program.records.any (fun r => r.origin == origin && !r.vtable.isEmpty)
  for (d,p) in extra do
    locals := locals.insert (Source.Targets.name d.procedure.get!.name) p
  let project := fun (d : Source.Declaration) => Id.run do
    let some p := d.procedure | return d
    if p.frame.logical.isNone then return d
    let inferred := (locals[Source.Targets.name p.name]?).elim [] fun q => inferredLoanTypes p.frame q.args
    if inferred.isEmpty then return if p.frame.hasAccessModes then d.writeFrame p.frame else d
    let types := Std.HashMap.ofList (inferred.map fun (f,t) => (f.name,t))
    let entry := p.frame.entry.map fun
      | .slot f => Source.Field.slot {f with type := types[f.name]? <|> f.type}
      | field => field
    return d.writeFrame {p.frame with entry}
  let root := {root with declarations := root.declarations.map project}
  return ⟨root,withAliases root (extra.map (project ·.1)),locals,imported,retainSource⟩

/-- File capture has already succeeded. Preserve token diagnostics from
    lowering and classify pure Core refusals before crossing into IO. -/
private def admitted (files : Source.Files) (result : Except String α) : IO α :=
  IO.ofExcept <| result.mapError fun why =>
    if (diagnostic? why).isSome then why
    else (CoreRejection.admission files.sourcePaths.toList why).compress

def load (path : FilePath) (source : String) (r : Json) : IO Input := do
  let (files,providers) ← capture path source r
  let modules ← admitted files files.modules
  let program := (← admitted files (Frontend.declarations modules)).program
  let checked ← admitted files (Core.check program)
  let some root := modules.head? | throw (IO.userError "missing frame module")
  let extra := Thunk.mk (fun _ => publishedHeaders files root.file.get! modules.tail program)
  return ⟨Frame.moduleName path.toString source,root,modules.tail,files,providers,checked,
    Thunk.mk (fun _ => withAliases root (extra.get.map Prod.fst)),
    Thunk.mk (fun _ => physicalModule root program extra.get)⟩

/-- Use the loader's saved edges. Resolving a symlink again here could
    associate the checked text with a different destination. -/
def Input.sources (i : Input) : Authoring.CapturedSources := Id.run do
  let root := FilePath.mk i.root.file.get!
  let dir := root.parent.getD "."
  let label := root.fileName.getD ""
  let mut links := #[(label,root.toString)]
  let mut lookups : Std.HashMap (String × String) Authoring.LibraryLookup := {}
  for (path,src) in i.files.texts do
    let imports := i.files.importsAt path src
    let owner := i.files.frames[path]?.bind (·.sourceModule)
    for (dep,target) in imports do
      let (name,requested) := Source.importPath path owner dep
      let logical := Source.relativeImport requested dir
      links := links.push (logical,target)
      if ModuleGraph.standardLabel name then
        lookups := lookups.insert (logical,target) ⟨name,!dep.relative,none⟩
    if path == root.toString then
      for target in i.providers do
        links := links.push (Source.relativeImport target dir,target)
  return ⟨⟨label,links⟩,Std.HashMap.ofList i.files.sourceTexts,toJson i.root.imports,lookups⟩

end FrameRequest
end Vive.Surface.Driver
