-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Source.Signature.Render
import Vive.Surface.Driver.Origins
import Vive.Surface.Authoring.Graph
import Vive.Surface.Program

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

structure Input where
  name : String
  root : Source.Module
  files : Source.Files
  values? : Option Surface.Frontend
  checked : Core.Checked
  physical : Thunk Source.Module

/-- Capture physical file imports through the same loader as Core and package clients. -/
def capture (path : FilePath) (source : FileInput) (r : Json) : IO (Source.Files × Option Surface.Frontend) := do
  let entry ← ModuleGraph.overlayPath ((← IO.currentDir) / path)
  let dir := entry.parent.getD "."
  let mut supplied := [(entry.toString,source.text)]
  if let some obj := field? r "files" then
    for (name,value) in (← IO.ofExcept obj.getObj?).fold (fun xs k v => (k,v)::xs) [] do
      let actual ← ModuleGraph.overlayPath (dir / name)
      unless actual == entry do supplied := (actual.toString, ← IO.ofExcept value.getStr?) :: supplied
  let initial ← match source with
    | .raw _ => pure ({} : Source.Snapshot)
    | .modules graph => do
      let (_,frame,values?) ← IO.ofExcept (Source.frameGraph graph)
      pure (Source.Snapshot.withFrame {} entry.toString graph frame values?)
  let snap ← Source.Snapshot.capture [entry] supplied {} initial
  return (← IO.ofExcept snap.toFiles.bindFrameImports,snap.entryValues?)

/-- Export readonly obligations and the loans inferred from logical
    roles before specializing any generic declarations. -/
private def physicalModule (root : Source.Module) (procs : List Core.Proc) : Source.Module :=
  let args := Std.HashMap.ofList (procs.map fun p => (p.name,p.args))
  let declarations := root.declarations.map fun d => Id.run do
    let some p := d.procedure | return d
    if p.frame.logical.isNone then return d
    let inferred := (args[Source.Targets.name p.name]?).elim [] (inferredLoanTypes p.frame)
    if inferred.isEmpty then return if p.frame.hasReads then d.writeFrame p.frame else d
    let types := Std.HashMap.ofList (inferred.map fun (f,t) => (f.name,t))
    let entry := p.frame.entry.map fun
      | .slot f => Source.Field.slot {f with type := types[f.name]? <|> f.type}
      | field => field
    return d.writeFrame {p.frame with entry}
  {root with declarations}

/-- File capture has already succeeded. Preserve token diagnostics from
    lowering and classify pure Core refusals before crossing into IO. -/
private def admitted (files : Source.Files) (result : Except String α) : IO α :=
  IO.ofExcept <| result.mapError fun why =>
    if (diagnostic? why).isSome then why
    else (CoreRejection.admission files.sourcePaths.toList why).compress

def load (path : FilePath) (source : FileInput) (r : Json) : IO Input := do
  let (files,values?) ← capture path source r
  let modules ← admitted files files.modules
  let program := (← admitted files (Frontend.declarations modules)).program
  let checked ← admitted files (Core.check program)
  let some root := modules.head? | throw (IO.userError "missing frame module")
  return ⟨Frame.moduleName path.toString source.text,root,files,values?,checked,
    Thunk.mk (fun _ => physicalModule root program.procs)⟩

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
      let parent := (FilePath.mk path).parent.getD "."
      for (name,target) in capture.logicalFiles do
        if name == capture.entry then continue
        let logical := Source.relativeImport (parent / name) dir
        links := links.push (logical,target)
        if ModuleGraph.standardLabel name then
          lookups := lookups.insert (logical,target) ⟨name,true,some parent.toString⟩
    -- Value modules have lexical imports above and inferred provider
    -- roots here. The latter have no authored file import to pair with.
    if i.files.surfaceModules.contains path then
      for target in (i.files.dependencies.getD path []).reverse do
        links := links.push (Source.relativeImport target dir,target)
      continue
    let owner := i.files.frames[path]?.bind (·.sourceModule)
    for (dep,target) in i.files.importsAt path src do
      let (name,requested) := Source.importPath path owner dep.name
      let logical := Source.relativeImport requested dir
      links := links.push (logical,target)
      if ModuleGraph.standardLabel name then
        lookups := lookups.insert (logical,target) ⟨name,!Source.FileImport.isPath dep.name,none⟩
  return ⟨⟨label,links⟩,Std.HashMap.ofList i.files.sourceTexts,toJson i.root.imports,lookups⟩

end FrameRequest
end Vive.Surface.Driver
