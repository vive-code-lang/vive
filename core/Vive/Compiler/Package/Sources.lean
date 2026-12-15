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
  let lib ← Surface.ModuleGraph.library
  let dir := (lib / "std").toString ++ "/"
  let reason := s!"{path}: source lies outside package '{identity}'."
  if path.startsWith dir && path.endsWith ".vive" then
    let name := ((path.drop dir.length).dropRight ".vive".length).replace "/" "."
    throw (IO.userError s!"{reason} Import std.{name} and select \"{name}\" in std.modules in vive.toml.")
  throw (IO.userError s!"{reason} Declare the dependency in vive.toml.")

private structure ImportedHeaders where
  frames : Std.HashMap String FrameSyntax.Frame
  shapes : Surface.Frame.RecordShapes
  codes : Surface.Frame.Codes
  tables : Surface.Frame.Tables

private def ImportedHeaders.read (identity : Option String) (deps : List Unit) : Result ImportedHeaders := do
  let home := identity.map fun id => (id,id ++ "/")
  let mut frames : Std.HashMap String FrameSyntax.Frame := {}
  let mut shapes : Surface.Frame.RecordShapes := {}
  let mut codes : Surface.Frame.Codes := {}
  let mut tables : Surface.Frame.Tables := {}
  for dep in deps do
    for file in dep.headers do
      -- A bundled dependency can contain modules beyond its manifest roots.
      if let some (identity,home) := home then
        if file.file.any (·.startsWith home) then
          throw s!"a dependency already contains package '{identity}'"
      for d in file.declarations do
        if d.words.head? == some "frame" then
          for f in (← Frontend.Layouts.schema (file.file.getD "") {} d).rev do frames := frames.insert f.key f
        shapes ← Source.Headers.importShape shapes d
        codes ← Surface.Frame.CodeColumns.addHeader codes d
        unless d.isPrivate do
          codes := codes.includeVariant d.header
        if let "table" :: name :: _ :: _ := d.words then
          unless tables.contains name do tables ← Source.NumericTables.declare tables d
        for (column,kind) in ← Surface.Frame.CodeColumns.tables d do
          tables := tables.insert column kind
  return ⟨frames,shapes,codes,tables⟩

/-- Restore lexical template scopes from the same declarations used to admit package clients. -/
def reviewInputs (units : List Unit) (templates : Surface.Package.Templates)
    (bindings : Surface.Package.TemplateBindings) : Result Source.Files := do
  let data ← ImportedHeaders.read none units
  let forms := Std.HashMap.ofList (← readTemplates templates)
  let archived := Std.HashMap.ofList bindings
  -- Signature-only files store complete input groups without a lexical scope.
  let mut scopes := archived
  for (key,f) in forms do
    if f.signature?.isSome && !archived.contains f.file then
      let ns := scopes.getD f.file {}
      scopes := scopes.insert f.file {ns with templates := ns.templates.insert key key}
  let calls ← dependencyCalls units true
  -- Bound targets look up public workers in shared and private workers by their linker ID.
  let calls := {calls with shared := calls.own,definitions := archived,frames := data.frames,tables.workers := data.tables}
  let codes := {data.codes with products := Thunk.mk fun _ => Source.Headers.Products.index ⟨data.shapes,calls⟩}
  let mut owns : Std.HashMap String Source.Symbols := {}
  for h in units.flatMap (·.headers) do
    let some file := h.file | continue
    let types := h.declarations.toList.filterMap fun d =>
      if let "frame" :: name :: _ := d.words then some (Source.Targets.name name)
      else Surface.Frame.TypeNames.declared? d
    owns := owns.insert file (.ofList (types.map fun n => (n,n)))
  let names : Std.HashMap String Source.FileNames := scopes.map fun file ns =>
    let local_ := ns.templates.filter fun _ key => (forms[key]?).any fun f => f.file == file
    {toFileExports := ns, own := {templates := local_,nominals := owns.getD file {}}}
  let families := names.map fun _ ns =>
    ns.own.templates.filterMap fun _ key => forms[key]?
  let files : Source.Files := {names,families,templateBindings := archived,publicCalls := calls}
  let types : String → Surface.Frame.TypeNames := fun file => (archived.getD file {}).nominals
  let headers ← files.headerScopes [] types forms {} (fun file => (names.getD file {}).catalog (.pure codes))
  let frameImports : _ → Source.FrameInterface := fun file =>
    {calls,shapes := data.shapes,inputs? := (headers file).inputs?}
  return {files with readerInputs? := some ⟨headers,{}⟩,frameImports := names.map fun file _ => frameImports file}

/-- Declarations, aliases and explicit import selections all come from
    the file reader. Imported type layouts remain keyed by exact symbol. -/
private def ImportedHeaders.bind (inputs : ImportedHeaders) (captured : Source.Files)
    (symbols : Source.FileSymbols) (dependencies : Surface.Frame.Callables)
    (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool) : Result Source.Files := do
  let ⟨frames,shapes,codes,tables⟩ := inputs
  Source.checkFrameNames frames fun key => (dependencies.typeOrigins.getD key []).head?
  let dependencies := {dependencies with tables.workers := tables}
  let codes := {codes with products := Thunk.mk fun _ => Source.Headers.Products.index ⟨shapes,dependencies⟩}
  let files ← captured.bindFrameImports none dependencies symbols (fun _ => {}) codes templates retainReaderTypes
  if frames.isEmpty && shapes.direct.isEmpty && tables.isEmpty then return files
  let frameImports := files.frameImports.map fun file env =>
    {env with
      calls.frames := Source.FileExports.overlay env.calls.frames frames
      shapes := if shapes.direct.isEmpty then env.shapes else
        {shapes.includeDirect env.shapes with indirect := env.shapes.indirect}
      tables := if tables.isEmpty then env.tables else env.tables.insertMany ((files.names.getD file {}).selectTables tables)}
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
    let sourceSite? := d.sourceSite?.map fun (p,site) => (origin p,site)
    let signature? := d.signature?.map fun
      | .whole sig => .whole {sig with privateSlots? := sig.privateSlots?.map fun (_,slots) => (file,slots)}
      | other => other
    (names.own.templates[name]!,{d with file,sourceSite?,signature?, selectors := ⟨_,rfl⟩}) :: rows
  if defs.isEmpty then return {out with templates}
  let scope := names.definition (files.preparedFrames.getD path {}).scope.calls.methods
  return {out with templates,templateBindings := (file,scope) :: out.templateBindings}

/-- An editor replays the exact expanded headers and lexical scope used
    in admission. Imported template sites retain their own origin. -/
private def captureBody (prepared : Surface.Package.Prepared) (files : Source.Files)
    (origin : String → String) (path src : String) : Surface.Package.Prepared := Id.run do
  let imports := files.frameImports.getD path {}
  let raw := files.preparedFrames.getD path {}
  let key := origin path
  let lexical := prepared.lexical.insert key (raw.localScope imports)
  let owner? := files.owners[path]?.map origin
  if raw.headers.isEmpty && raw.expansion.isNone && owner?.isNone then return {prepared with lexical}
  let capture := Surface.Package.FramedText.ofFile src raw (files.names.getD path {})
  let expansion := capture.expansion.map fun e =>
    {e with localFamilyFile := none, sites := e.sites.map fun site =>
      {site with file := if site.file == e.localFamilyFile then none else site.file.map origin}}
  let headers := capture.headers.map fun _ h =>
    {h with declaration.header.file := h.declaration.header.file.map origin}
  -- An expanded interface still marks the declarations that supply separate bodies.
  let bodyInputs? := if raw.expansion.isNone || files.interfaces.contains path then some (imports,raw) else none
  let direct := prepared.direct.insert key {capture with headers, expansion, origin, owner?, bodyInputs?}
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

/-- Use the same identities for source locations, declarations and dependencies. -/
def sourceOrigin (i : Surface.Package.Inputs) (path : String) :=
  if path.startsWith i.directory then i.identity ++ "/" ++ path.drop i.directory.length
  else i.scope.names.getD path path

def moduleLabels (i : Surface.Package.Inputs) (path : String) (unit : Source.Module) : Source.Module :=
  let owner := (i.memberOwner? path).getD ""
  let declarations := if owner.isEmpty then unit.declarations else unit.declarations.map fun d =>
    -- The layout's authored label and file identify its protected fields.
    if d.isPrivate || d.header.words.head? == some "frame" then d else
      {d with sourceName? := d.sourceName?.map (owner ++ "." ++ ·)}
  {unit with declarations,dependencies := unit.dependencies.map (sourceOrigin i)}

def boundModules (i : Surface.Package.Inputs) (files : Source.Files) : Result (List Source.Module) :=
  files.mapModules (some (sourceOrigin i)) fun (path,_) result => result.map (moduleLabels i path)

/-- Once the files are captured, all declarations, bodies and editor scopes
    come from that same snapshot. -/
def bindSources (r : SourceRequest) (deps : List Unit) (inputs : Surface.Package.Inputs)
    (captured : Source.Files) (editor retainReaderTypes : Bool) : Result LoadedSources := do
  let uses ← inputs.importUses captured (r.dependencyNames.getD [])
  let templates ← r.families
  let bindings := r.templateBindings.getD []
  let dependencies ← dependencyCalls deps (!bindings.isEmpty)
  let captured := {captured with templateBindings := .ofList bindings}
  let imports ← ImportedHeaders.read (some r.identity) deps
  let files ← imports.bind captured ⟨inputs.symbols⟩ dependencies templates retainReaderTypes
  let (files,initial) ← inputs.bindBodies files (inputs.publish files)
  let modules ← boundModules inputs files
  let origin := sourceOrigin inputs
  let prepared := files.texts.foldl (init := initial) fun out (path,src) =>
    let out := collectTemplates files origin path out
    if editor then captureBody out files origin path src else out
  let prepared := {prepared with uses,templates := ← unionBy prepared.templates Prod.fst toJson}
  let paths := (r.providers.flatMap fun (a,b) => [inputs.directory ++ a,inputs.directory ++ b]) ++ files.sourcePaths.toList
  let localFiles := !editor && r.contract.isNone && r.providers.isEmpty && (r.logicalModules.getD []).isEmpty &&
    r.sources.all (fun p => !(System.FilePath.mk p).isAbsolute) && files.localImports && files.aliases.isEmpty
  return ⟨files,modules,Analysis.unique paths,localFiles,prepared,editor⟩

def SourceRequest.resolveProviders (r : SourceRequest) (dir : String) : IO Source.Implementations := do
  let mut choices := {}
  for (a,b) in r.providers do
    choices := choices.insert (← IO.FS.realPath (dir ++ a)).toString (← IO.FS.realPath (dir ++ b)).toString
  return choices

def loadSources (r : SourceRequest) (deps : List Unit) (overlay : Option (Std.HashMap String String)) (retainReaderTypes := false) :
    IO LoadedSources := do
  let root ← IO.FS.realPath r.directory
  let dir := root.toString ++ "/"
  let choices ← r.resolveProviders dir
  let inputs ← Surface.Package.inputFiles root choices r.identity r.sources (r.logicalModules.getD [])
    (r.logicalImports.getD []) (r.dependencyNames.getD [])
  let captured ← Source.captureRoots inputs.roots.toList (overlay.getD {}).toList choices
    (modules := inputs.modules) (owners := inputs.owners)
    (interfaces := Std.HashSet.ofList inputs.interfaces.values)
  for (path,_) in captured.texts do
    unless path.startsWith dir do outsideSource r.identity path
  IO.ofExcept (bindSources r deps inputs captured overlay.isSome retainReaderTypes)

end Vive.Compiler.Package
