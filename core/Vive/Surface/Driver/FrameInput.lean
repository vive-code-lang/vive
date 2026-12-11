-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Source.Signature.Render
import Vive.Surface.Driver.Origins
import Vive.Surface.Driver.Module

namespace Vive.Surface.Driver
open Lean _root_.System

/-- The lexical traversal classifies a braced module using the tokens it parses. -/
inductive FileInput where
  | raw (source : String)
  | modules (graph : ModuleGraph)

def FileInput.text : FileInput → String
  | .raw text => text
  | .modules graph => graph.modules[0]!.source

def FileInput.read (path : FilePath) (opts : Program.LoadOptions) (supplied : Option String) : IO FileInput := do
  let text? ← match supplied with
    | some text => pure (some text)
    | none => try pure (String.fromUTF8? (← Source.readRegularFile path)) catch _ => pure none
  if let some text := text? then
    if !Preamble.present text && Source.isPhysicalSource text then return .raw text
  let standalone := (opts.features.getObjValAs? Bool "isolated_failure_scopes").toOption.getD false
  return .modules (← ModuleGraph.load path supplied opts.files standalone (if supplied.isNone then text? else none))

namespace FrameRequest

/-- Names visible from the exported root, before specialization. -/
structure Physical where
  root : Source.Module
  locals : Std.HashMap String Core.Proc
  imported : Std.HashSet String
  /-- Plain procedure text cannot carry the root's lexical authority or binding metadata. -/
  retainSource : Bool

def Physical.occupied (m : Physical) (name : String) : Bool :=
  m.locals.contains name || m.imported.contains name

structure Input where
  name : String
  root : Source.Module
  files : Source.Files
  values? : Option Surface.Frontend
  providers : List String
  checked : Core.Checked
  physical : Thunk Physical

/-- Capture physical file imports through the same loader as Core and package clients. -/
def capture (path : FilePath) (source : FileInput) (r : Json) :
    IO (Source.Files × Option Surface.Frontend × List String) := do
  let entry ← ModuleGraph.overlayPath ((← IO.currentDir) / path)
  let dir := entry.parent.getD "."
  let mut supplied := [(entry.toString,source.text)]
  if let some obj := field? r "files" then
    for (name,value) in (← IO.ofExcept obj.getObj?).fold (fun xs k v => (k,v)::xs) [] do
      let actual ← ModuleGraph.overlayPath (dir / name)
      unless actual == entry do supplied := (actual.toString, ← IO.ofExcept value.getStr?) :: supplied
  let graph := match source with
    | .raw _ => none
    | .modules graph => some graph
  let providers ← ModuleGraph.providerPaths (← IO.ofExcept (providerFiles r))
  let (files,values) ← Source.loadEntry entry supplied graph providers
  let selected := ((files.dependencies.getD entry.toString []).take providers.length).reverse
  return (files,values,selected)

/-- Export input access modes and the loans inferred from logical
    roles before specializing any generic declarations. -/
private def physicalModule (root : Source.Module) (program : Core.Program) : Physical := Id.run do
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
  let declarations := root.declarations.map fun d => Id.run do
    let some p := d.procedure | return d
    if p.frame.logical.isNone then return d
    let inferred := (locals[Source.Targets.name p.name]?).elim [] fun q => inferredLoanTypes p.frame q.args
    if inferred.isEmpty then return if p.frame.hasAccessModes then d.writeFrame p.frame else d
    let types := Std.HashMap.ofList (inferred.map fun (f,t) => (f.name,t))
    let entry := p.frame.entry.map fun
      | .slot f => Source.Field.slot {f with type := types[f.name]? <|> f.type}
      | field => field
    return d.writeFrame {p.frame with entry}
  return ⟨{root with declarations},locals,imported,retainSource⟩

/-- File capture has already succeeded. Preserve token diagnostics from
    lowering and classify pure Core refusals before crossing into IO. -/
private def admitted (files : Source.Files) (result : Except String α) : IO α :=
  IO.ofExcept <| result.mapError fun why =>
    if (diagnostic? why).isSome then why
    else (CoreRejection.admission files.sourcePaths.toList why).compress

def load (path : FilePath) (source : FileInput) (r : Json) : IO Input := do
  let (files,values?,providers) ← capture path source r
  let modules ← admitted files files.modules
  let program := (← admitted files (Frontend.declarations modules)).program
  let checked ← admitted files (Core.check program)
  let some root := modules.head? | throw (IO.userError "missing frame module")
  return ⟨Frame.moduleName path.toString source.text,root,files,values?,providers,checked,
    Thunk.mk (fun _ => physicalModule root program)⟩

/-- Use the loader's saved edges. Resolving a symlink again here could
    associate the checked text with a different destination. -/
def Input.sources (i : Input) : Authoring.CapturedSources := Id.run do
  let root := FilePath.mk i.root.file.get!
  let dir := root.parent.getD "."
  let label := root.fileName.getD ""
  let mut links := #[(label,root.toString)]
  let mut lookups : Std.HashMap (String × String) Authoring.LibraryLookup := {}
  for (path,src) in i.files.texts do
    if let some capture := i.files.surfaceCaptures[path]? then
      let parent := Source.labelRoot path capture.entry
      for (name,target) in capture.logicalFiles do
        if name == capture.entry then continue
        let logical := Source.relativeImport (parent / name) dir
        links := links.push (logical,target)
        if ModuleGraph.standardLabel name then
          lookups := lookups.insert (logical,target) ⟨name,true,some parent.toString⟩
    let imports := if i.files.surfaceModules.contains path then #[] else i.files.importsAt path src
    let owner := i.files.frames[path]?.bind (·.sourceModule)
    for (dep,target) in imports do
      let (name,requested) := Source.importPath path owner dep.name
      let logical := Source.relativeImport requested dir
      links := links.push (logical,target)
      if ModuleGraph.standardLabel name then
        lookups := lookups.insert (logical,target) ⟨name,!Source.FileImport.isPath dep.name,none⟩
    if i.files.surfaceCaptures.contains path || (path == root.toString && !i.providers.isEmpty) then
      for target in i.files.providerRoots path imports.size do
        links := links.push (Source.relativeImport target dir,target)
  return ⟨⟨label,links⟩,Std.HashMap.ofList i.files.sourceTexts,toJson i.root.imports,lookups⟩

end FrameRequest
end Vive.Surface.Driver
