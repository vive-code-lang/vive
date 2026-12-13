-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unique
import Vive.Compiler.Package.Imports
import Vive.Compiler.Package.Scope
import Vive.Core.Declarations.Checked
import Vive.Surface.Package.Manifest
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
  standardValues : Option (List String) := none
  templates : Option (List String) := none
  templateImports : Option Templates := none
  logicalModules : Option (List Surface.Package.ModuleSpec) := none
  logicalImports : Option (List Json) := none
  providers : List (String × String) := []
  imports : List String := []
  previous : Option String := none
  memoRecords : Option RecordTerms := none
  contract : Option String := none
  dataSymbols : Option (List (String × Nat)) := none
  deriving FromJson

def declarations (units : List Unit) : Result Declarations.Interface := do
  let checked ← link units
  let rows := Member.requirementsByName (units.flatMap (·.members))
  return Declarations.ofChecked checked rows

private structure PhysicalSources where
  files : Source.Files
  modules : List Source.Module
  paths : List String
  localFiles : Bool
  direct : Std.HashMap String Surface.Package.FramedText
  lexical : Std.HashMap String Source.FrameInterface
  templates : Templates

private def outsideSource (identity path : String) : IO PUnit := do
  let lib ← Surface.ModuleGraph.libraries
  let moduleIn := fun (base : System.FilePath) =>
    let dir := (base / "std").toString ++ "/"
    if path.startsWith dir && path.endsWith ".vive" then some ((path.drop dir.length).dropRight ".vive".length)
    else none
  let reason := s!"{path}: source lies outside package '{identity}'."
  if let some name := moduleIn lib.surface then
    throw (IO.userError s!"{reason} In vive.toml, list the caller in the surface field of a named [[module]] and select \"std.{name}\" in std.modules under [dependencies].")
  if let some name := moduleIn lib.core then
    throw (IO.userError s!"{reason} Remove the file import and select \"{name}\" in std.modules under [dependencies] in vive.toml.")
  throw (IO.userError s!"{reason} Declare the dependency in vive.toml.")

private abbrev FileScopes := Std.HashMap String Surface.Package.Names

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

/-- Physical files see the imported shapes. Each named module also sees
    the prepared shapes and resolves calls in its own lexical scope. -/
private def ImportedHeaders.bind (inputs : ImportedHeaders) (captured : Source.Files)
    (prepared : Surface.Package.Prepared) (logical : FileScopes)
    (dependencies : Surface.Frame.Callables) (templates : Surface.Frame.DeclarationFamilies)
    (retainReaderTypes : Bool) : Result Source.Files := do
  let ⟨imported,codes,tables⟩ := inputs
  let symbol := fun (path name : String) => (logical[path]?).elim name (·.local name)
  let declarationCodes := {codes with nominal? := fun key => if dependencies.knowsType key then some key else none}
  let linked ← captured.bindFileNames
  -- A public declaration can belong to another file in the same
  -- registered module. Keep its name through both lowering and replay.
  let names := linked.names.map fun path scope =>
    match logical[path]? with
    | none => scope
    | some ctx => {scope with opened := scope.opened.filter fun n _ => ctx.local n == n}
  let files := {linked with names}
  let files ← files.bindHeaders none dependencies symbol
    (fun path => (logical[path]?).elim {} (·.typeNames)) declarationCodes templates retainReaderTypes
  let mut shapes := imported
  for (_,p) in prepared.frames do
    for d in p.unit.declarations do shapes ← Source.Headers.importShape shapes d
  let mut associated := files.publicCalls.associated
  let mut frameImports := files.frameImports
  let visibleShapes := fun (outer inner : Surface.Frame.RecordShapes) =>
    { outer.includeDirect inner with indirect := inner.indirect }
  if !codes.staticTables.isEmpty || !codes.direct.isEmpty || !imported.direct.isEmpty || !tables.isEmpty then
    frameImports := frameImports.map fun path env =>
      {env with
        codes := if codes.direct.isEmpty then env.codes.includeTables codes else
          {env.codes.includeTables codes with direct := codes.direct.insertMany env.codes.direct.toList}
        shapes := if imported.direct.isEmpty || logical.contains path then env.shapes else
          visibleShapes imported env.shapes
        tables := if tables.isEmpty then env.tables else tables.insertMany env.tables.toList}
  let directory := prepared.frameDirectory files.publicCalls
  for (path,ctx) in logical do
    if let some env := frameImports[path]? then
      let calls := directory.frameScope ctx env.calls
      if let some frame := files.frames[path]? then
        let own ← Source.FrameInterface.ofModule frame.unit
        associated := Surface.Frame.Interface.index (calls.withLocals own.calls).firstMember? own.calls.associated associated
      frameImports := frameImports.insert path {env with calls,shapes := visibleShapes shapes env.shapes}
  if !associated.isEmpty then
    frameImports := frameImports.map fun _ env => {env with calls := {env.calls with associated}}
  return {files with frameImports}

private def templatesFor (files : Source.Files) (origin : String → String) (path src : String) : Result Templates := do
  let env := files.frameImports.getD path {}
  let definitions ← Surface.Frame.declarationFamilies path src
  let groups := env.ownInputs.map fun _ d =>
    {d with sourceSite? := d.sourceSite?.map fun (file,col) => (origin file,col)}
  return (Surface.Frame.Collection.captureModes (origin path) (definitions.union groups) env.templates).toList

private def locate (file : Option String) (d : Source.Declaration) :=
  let site := fun (l : Source.Line) => {l with file}
  {d with header := site d.header, body := d.body.map site}

private structure Replay where
  lexical : Source.FrameInterface
  direct? : Option Surface.Package.FramedText := none

/-- An editor needs the scope that chose fresh worker names. The compiled
    headers already contain those generated workers. -/
private def replay? (files : Source.Files) (names : Option Surface.Package.Names)
    (origin : String → String) (path src : String) : Result (Option Replay) := do
  let imports := files.frameImports.getD path {}
  if let some frame := files.frames[path]? then
    let own ← Source.FrameInterface.ofModule frame.unit
    return some {lexical := imports.includeProvider own}
  let raw := files.preparedFrames.getD path {}
  if raw.headers.isEmpty && !Source.hasEmbedded src then return none
  let capture := Surface.Package.FramedText.ofFile src raw (files.names.getD path {}) imports.tables names
  -- Match the package labels in Files.moduleAt. Classify family rows before
  -- relabeling so a supplied filename cannot acquire local authority.
  let expansion := capture.expansion.map fun e =>
    {e with localFamilyFile := none, sites := e.sites.map fun site =>
      {site with file := if site.file == e.localFamilyFile then none else site.file.map origin}}
  let headers := capture.headers.map fun _ h =>
    {h with declaration.header.file := h.declaration.header.file.map origin}
  let bodyInputs? := if raw.expansion.isNone && capture.owner?.isNone then some (imports,raw) else none
  return some ⟨imports.includeProvider raw.localScope,some {capture with headers, expansion, bodyInputs?}⟩

private def loadPhysical (r : SourceRequest) (deps : List Unit) (overlay : Option (Std.HashMap String String))
    (root : System.FilePath) (choices : Source.Implementations) (dependencies : Surface.Frame.Callables)
    (prepared : Surface.Package.Prepared) (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool) : IO PhysicalSources := do
  let dir := root.toString ++ "/"
  let mut logical : FileScopes := {}
  for info in prepared.infos do
    let ctx ← IO.ofExcept (info.names prepared.scope)
    let ctx := {ctx with privateNames := prepared.privateNames.getD info.disk {}}
    logical := logical.insert (← Surface.ModuleGraph.overlayPath (root / info.disk)).toString ctx
  let home := r.identity ++ "/"
  let origin := fun (path : String) =>
    if path.startsWith dir then home ++ path.drop dir.length else path
  let mut supplied := (overlay.getD {}).toList
  for (disk,text) in prepared.coreText do
    supplied := ((← Surface.ModuleGraph.overlayPath (root / disk)).toString,text) :: supplied
  let providers := (r.standardValues.getD []).filterMap Surface.ModuleGraph.providerFile?
  let roots := r.sources ++ providers.filter (!r.sources.contains ·) ++ prepared.coreText.toList.map Prod.fst
  let imports ← IO.ofExcept (ImportedHeaders.read r.identity deps)
  let captured ← Source.captureRoots (roots.map fun s => root / System.FilePath.mk s) supplied choices prepared.frames
  let files ← IO.ofExcept (imports.bind captured prepared logical dependencies templates retainReaderTypes)
  let mut modules := #[]
  let mut direct := prepared.direct
  let mut lexical := prepared.lexical
  let mut compiled := prepared.compiled
  let mut published : Templates := []
  let mut wanted := files.exportedFiles ((r.templates.getD []).map (dir ++ ·))
  let rows ← IO.ofExcept (files.mapModules (some origin) fun src result => pure (src,result))
  for ((path,src),result) in rows do
    unless path.startsWith dir do outsideSource r.identity path
    if let some capture := files.surfaceCaptures[path]? then
      for (_,target) in capture.logicalFiles do
        unless target.startsWith dir do outsideSource r.identity target
    if !wanted.isEmpty && wanted.contains path then
      published := (← IO.ofExcept (templatesFor files origin path src)) ++ published
      wanted := wanted.erase path
    let m ← IO.ofExcept result
    let m := {m with dependencies := m.dependencies.map origin}
    let names := logical[path]?
    if let some ctx := names then
      let m ← IO.ofExcept (Surface.Package.linkCore ctx m)
      let values := compiled[ctx.file]?.map (·.declarations) |>.getD #[]
      compiled := compiled.erase ctx.file
      modules := modules.push {m with declarations := m.declarations ++ values.map (locate m.file)}
    else modules := modules.push m
    if overlay.isSome then
      if let some replay ← IO.ofExcept (replay? files names origin path src) then
        let key := origin path
        lexical := lexical.insert key replay.lexical
        if let some text := replay.direct? then direct := direct.insert key text
  for info in prepared.infos do
    if let some m := compiled[info.disk]? then
      let path := some (r.identity ++ "/" ++ info.disk)
      let m := {m with file := path, declarations := m.declarations.map (locate path)}
      modules := modules.push m
  unless wanted.isEmpty do
    throw (IO.userError s!"template file '{wanted.toList.head!.drop dir.length}' is not a source of '{r.identity}'")
  let relativeSource := fun (path : String) => path.endsWith ".vive" && !(System.FilePath.mk path).isAbsolute
  let localFiles := overlay.isNone && r.contract.isNone && r.providers.isEmpty &&
    (r.logicalModules.getD []).isEmpty && r.sources.all relativeSource &&
    files.localImports && files.aliases.isEmpty && files.surfaceModules.isEmpty && files.frames.isEmpty
  let paths := prepared.paths.toList ++ (r.providers.flatMap fun (a,b) => [dir++a,dir++b]) ++ files.sourcePaths.toList
  return ⟨files,modules.toList,Analysis.unique paths,localFiles,direct,lexical,← IO.ofExcept (unionBy published Prod.fst toJson)⟩

def SourceRequest.logicalFiles (r : SourceRequest) :=
  (r.logicalModules.getD []).flatMap fun spec => spec.interface.toList ++ spec.core.getD [] ++ spec.surface.getD []

/-- A relative manifest spelling can itself start with the package's
    identity. Distinguish it from a later package-qualified Core label
    when returning a logical source failure to an overlay client. -/
def SourceRequest.logicalIssue (r : SourceRequest) (root : System.FilePath) (overlay : Bool) (e : IO.Error) : IO.Error :=
  match e with
  | .userError message =>
    if overlay && message.startsWith (r.identity ++ "/") &&
        r.logicalFiles.any (fun file => !(System.FilePath.mk file).isAbsolute && message.startsWith (file ++ ":")) then
      .userError (root.toString ++ "/" ++ message)
    else e
  | _ => e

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
  let dependencies ← IO.ofExcept (dependencyCalls deps)
  let prepared ← if specs.isEmpty then pure {} else
    EStateM.adaptExcept (r.logicalIssue root overlay.isSome) do
      let inputs ← Surface.Package.inputFiles root r.identity r.sources specs (r.logicalImports.getD []) choices (overlay.getD {}) templates
      let provider ← if inputs.usesProvider then
        pure (some (Surface.Provider.Catalog.ofInterface (← IO.ofExcept (declarations deps))))
      else pure none
      IO.ofExcept (Surface.Package.prepare inputs provider overlay.isSome dependencies)
  let files ← loadPhysical r deps overlay root choices dependencies prepared templates retainReaderTypes
  let localAliases := files.files.preparedFrames.fold (init := #[]) fun out file f =>
    out ++ f.localNames.aliases.map fun a =>
      if a.kind != .method then a else
        let imports := (files.files.frameImports.getD file {}).calls
        let name := (imports.memberTarget? a.target).getD a.target
        {a with target := (files.files.names[file]?).elim name (·.symbol name)}
  let prepared := {prepared with
    localAliases, direct := files.direct, lexical := files.lexical, templates := files.templates}
  return ⟨files.files,files.modules,files.paths,files.localFiles,prepared,overlay.isSome⟩

end Vive.Compiler.Package
