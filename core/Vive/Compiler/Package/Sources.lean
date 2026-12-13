-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Compiler.Package.Imports
import Vive.Compiler.Package.Scope
import Vive.Source.Module
import Vive.Surface.Package.Sources

/-! Capture package sources and bind their lexical scopes before admission. -/
namespace Vive.Compiler.Package
open Lean Core
open Surface.Package (Templates)
open scoped TreeCodec

structure SourceRequest where
  identity : String
  directory : String
  sources : List String
  dependencyNames : Option (List (String × String)) := none
  templateImports : Option Templates := none
  templateBindings : Option Surface.Package.TemplateBindings := none
  logicalModules : Option (List Surface.Package.ModuleSpec) := none
  logicalImports : Option (List Json) := none
  providers : List (String × String) := []
  imports : List String := []
  previous : Option String := none
  memoRecords : Option RecordTerms := none
  contract : Option String := none
  dataSymbols : Option (List (String × Nat)) := none
  deriving FromJson

private def outsideSource (identity path : String) : IO PUnit := do
  let lib ← Surface.ModuleGraph.libraries
  let dir := (lib.core / "std").toString ++ "/"
  let reason := s!"{path}: source lies outside package '{identity}'."
  if path.startsWith dir && path.endsWith ".vive" then
    let name := ((path.drop dir.length).dropRight ".vive".length).replace "/" "."
    throw (IO.userError s!"{reason} Import std.{name} and select \"{name}\" in std.modules in vive.toml.")
  throw (IO.userError s!"{reason} Declare the dependency in vive.toml.")

private structure ImportedHeaders where
  shapes : Surface.Frame.RecordShapes
  codes : Surface.Frame.Codes
  tables : Surface.Frame.Tables

private def ImportedHeaders.read (identity : String) (deps : List Unit) : Result ImportedHeaders := do
  let home := identity ++ "/"
  let mut shapes : Surface.Frame.RecordShapes := {}
  let mut codes : Surface.Frame.Codes := {}
  let mut tables : Surface.Frame.Tables := {}
  for dep in deps do
    for file in dep.headers do
      -- A bundled dependency can contain modules beyond its manifest roots.
      if file.file.any (·.startsWith home) then
        throw s!"a dependency already contains package '{identity}'"
      for d in file.declarations do
        shapes ← Source.Headers.importShape shapes d
        codes ← Surface.Frame.CodeColumns.addHeader codes d
        if let ["table",name,_] := d.words then
          unless tables.contains name do tables := Source.Headers.addTable tables d.words
        for (column,kind) in ← Surface.Frame.CodeColumns.tables d do
          tables := tables.insert column kind
  return ⟨shapes,codes,tables⟩

/-- Declarations, aliases and explicit import selections all come from
    the file reader. Imported type layouts remain keyed by exact symbol. -/
private def ImportedHeaders.bind (inputs : ImportedHeaders) (captured : Source.Files)
    (symbols : String → String → String) (dependencies : Surface.Frame.Callables)
    (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool) : Result Source.Files := do
  let ⟨shapes,codes,tables⟩ := inputs
  let files ← captured.bindFrameImports none dependencies symbols (fun _ => {}) codes templates retainReaderTypes
  if codes.staticTables.isEmpty && codes.direct.isEmpty && shapes.direct.isEmpty && tables.isEmpty then return files
  let frameImports := files.frameImports.map fun _ env =>
    {env with
      codes := if codes.direct.isEmpty then env.codes.includeTables codes else
        {env.codes.includeTables codes with direct := codes.direct.insertMany env.codes.direct.toList}
      shapes := if shapes.direct.isEmpty then env.shapes else
        {shapes.includeDirect env.shapes with indirect := env.shapes.indirect}
      tables := if tables.isEmpty then env.tables else tables.insertMany env.tables.toList}
  return {files with frameImports}

/-- A nested literal resolves at its definition even after packing. Keep its
    private helpers and lexical selections separate from the public exports. -/
private def collectTemplates (files : Source.Files) (origin : String → String)
    (path : String) (out : Surface.Package.Prepared) : Surface.Package.Prepared := Id.run do
  let names := files.names.getD path {}
  if names.own.templates.isEmpty then return out
  let defs := files.families.getD path {}
  let groups := (files.frameImports.getD path {}).ownInputs
  let file := origin path
  let templates := (defs.union groups).fold (init := out.templates) fun rows name d =>
    let sourceSite? := d.sourceSite?.map fun (p,col) => (origin p,col)
    (names.own.templates[name]!,{d with file,sourceSite?}) :: rows
  if defs.isEmpty then return {out with templates}
  let aliases := Surface.Package.fileAliases files path (files.preparedFrames.getD path {})
  let own := {names.own with inherent := names.inherent}.indexMethods
  let scope := {names.toFileExports with inherent := own.inherent}
  let scope := aliases.foldl (init := scope) fun scope a =>
    match a.kind with
    | .nominal => {scope with nominals := scope.nominals.insert a.name a.target}
    | .procedure => {scope with procedures := scope.procedures.insert a.name (names.symbol a.target)}
    | .method => {scope with methods := scope.methods.insert a.name a.target}
  return {out with templates,templateBindings := (file,scope) :: out.templateBindings}

/-- An editor replays the exact expanded headers and lexical scope used
    in admission. Imported template sites retain their own origin. -/
private def captureBody (prepared : Surface.Package.Prepared) (files : Source.Files)
    (origin : String → String) (path src : String) : Surface.Package.Prepared := Id.run do
  let imports := files.frameImports.getD path {}
  let raw := files.preparedFrames.getD path {}
  let key := origin path
  let lexical := prepared.lexical.insert key (imports.includeProvider raw.localScope)
  if raw.headers.isEmpty then return {prepared with lexical}
  let capture := Surface.Package.FramedText.ofFile src raw (files.names.getD path {}) imports.tables
  let expansion := capture.expansion.map fun e =>
    {e with localFamilyFile := none, sites := e.sites.map fun site =>
      {site with file := if site.file == e.localFamilyFile then none else site.file.map origin}}
  let headers := capture.headers.map fun _ h =>
    {h with declaration.header.file := h.declaration.header.file.map origin}
  let bodyInputs? := if raw.expansion.isNone then some (imports,raw) else none
  let direct := prepared.direct.insert key {capture with headers, expansion, bodyInputs?}
  return {prepared with lexical,direct}

def SourceRequest.logicalFiles (r : SourceRequest) :=
  (r.logicalModules.getD []).flatMap (·.files)

/-- The exact inputs used for body lowering, together with the modules ready
    for admission. A package inspection can query the same captured sources. -/
structure LoadedSources where
  files : Source.Files
  modules : List Source.Module
  paths : List String
  localFiles : Bool
  prepared : Surface.Package.Prepared
  editor : Bool

def SourceRequest.families (r : SourceRequest) : Result Surface.Frame.DeclarationFamilies := do
  return Std.HashMap.ofList (← readTemplates (r.templateImports.getD []))

def loadSources (r : SourceRequest) (deps : List Unit) (overlay : Option (Std.HashMap String String)) (retainReaderTypes := false) :
    IO LoadedSources := do
  let root ← IO.FS.realPath r.directory
  let dir := root.toString ++ "/"
  let mut choices := {}
  for (a,b) in r.providers do
    choices := choices.insert (← IO.FS.realPath (dir ++ a)).toString (← IO.FS.realPath (dir ++ b)).toString
  let templates ← IO.ofExcept r.families
  let specs := r.logicalModules.getD []
  let bindings := r.templateBindings.getD []
  let dependencies ← IO.ofExcept (dependencyCalls deps (!bindings.isEmpty))
  let inputs ← Surface.Package.inputFiles root r.identity r.sources specs (r.logicalImports.getD []) (r.dependencyNames.getD [])
  let captured ← Source.captureRoots inputs.roots.toList (overlay.getD {}).toList choices
    (modules := inputs.modules) (owners := inputs.owners)
    (interfaces := Std.HashSet.ofList inputs.interfaces.values)
  for (path,_) in captured.texts do
    unless path.startsWith dir do outsideSource r.identity path
  let captured := {captured with templateBindings := .ofList bindings}
  let imports ← IO.ofExcept (ImportedHeaders.read r.identity deps)
  let files ← IO.ofExcept (imports.bind captured inputs.symbol dependencies templates retainReaderTypes)
  let (files,initial) ← IO.ofExcept (inputs.bindBodies files (inputs.publish files))
  let mut prepared := initial
  let home := r.identity ++ "/"
  let origin := fun (path : String) =>
    if path.startsWith dir then home ++ path.drop dir.length else inputs.scope.names.getD path path
  let rows ← IO.ofExcept (files.mapModules (some origin) fun src result => do return (src,← result))
  let mut modules := #[]
  for ((path,src),unit) in rows do
    let owner := inputs.owners.getD path ""
    let qualify := fun n => if owner.isEmpty then n else owner ++ "." ++ n
    let declarations := unit.declarations.map fun d =>
      if d.isPrivate then d else {d with sourceName? := d.sourceName?.map qualify}
    modules := modules.push {unit with declarations,dependencies := unit.dependencies.map origin}
    prepared := collectTemplates files origin path prepared
    if overlay.isSome then prepared := captureBody prepared files origin path src
  prepared := {prepared with templates := ← IO.ofExcept (unionBy prepared.templates Prod.fst toJson)}
  let paths := (r.providers.flatMap fun (a,b) => [dir++a,dir++b]) ++ files.sourcePaths.toList
  let localFiles := overlay.isNone && r.contract.isNone && r.providers.isEmpty && specs.isEmpty &&
    r.sources.all (fun p => !(System.FilePath.mk p).isAbsolute) && files.localImports && files.aliases.isEmpty
  return ⟨files,modules.toList,Analysis.unique paths,localFiles,prepared,overlay.isSome⟩

end Vive.Compiler.Package
