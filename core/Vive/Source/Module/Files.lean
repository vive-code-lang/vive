-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import Vive.Source.Reachable
import Vive.Source.FrameSource
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.Heads
import Vive.Surface.Frame.Pending
import Vive.Surface.ModuleGraph.Capture
import Vive.ControlFlow.Forest

/-! A snapshot retains physical files, lexical dependencies and their original
    import order. These names and edges also determine visibility on replay. -/
namespace Vive.Source

abbrev Texts := List (String × String)

/-- Replaying an edited header needs the original imports. The body scope
    also includes local tables whose expanded line numbers may differ. -/
structure ReaderInputs where
  bindings : String → HeaderBindings
  imports : Std.HashMap String Surface.Frame.Codes

structure Files where
  texts : Texts := []
  dependencies : Std.HashMap String (List String) := {}
  /-- Redirected physical requests paired with their selected source or implementation. -/
  aliases : Array (String × String) := #[]
  /-- All physical imports name sibling files directly. -/
  localImports : Bool := true
  /-- A logical Surface import closure elaborates into its owning physical Core module. -/
  surfaceModules : Std.HashMap String Surface.Frontend.LinkedModule := {}
  frames : Std.HashMap String Surface.Frame.Pending := {}
  names : Std.HashMap String FileNames := {}
  surfaceCaptures : Std.HashMap String Surface.ModuleCapture := {}
  lexicalTexts : Std.HashMap String String := {}
  preparedFrames : Std.HashMap String FrameSource := {}
  /-- Retain the original header scope only for source replacement trials. -/
  readerInputs? : Option ReaderInputs := none
  frameImports : Std.HashMap String FrameInterface := {}
  publicCalls : Surface.Frame.Callables := {}

def Files.declaredModule? (files : Files) (path : String) : Option Module :=
  files.frames[path]?.map (·.unit) <|> files.surfaceModules[path]?.map (·.unit)

/-- Include lexical dependencies once without treating them as independently linked Core modules. -/
def Files.sourceTexts (files : Files) : Texts := Id.run do
  if files.lexicalTexts.isEmpty then return files.texts
  let mut seen := Std.HashSet.ofList (files.texts.map Prod.fst)
  let mut extra := []
  for (root,_) in files.texts do
    let some capture := files.surfaceCaptures[root]? | continue
    for (_,path) in capture.logicalFiles do
      unless seen.contains path do
        extra := (path,files.lexicalTexts.get! path) :: extra
        seen := seen.insert path
  return files.texts ++ extra.reverse

private def Files.lexicalPaths (files : Files) (root : String) : Array (String × String) := Id.run do
  let some capture := files.surfaceCaptures[root]? | return #[]
  let dir := labelRoot root capture.entry
  return capture.logicalFiles.map fun (label,path) => ((dir / label).toString, path)

/-- Copying siblings must preserve namespace directories used by an
    imported value module or by a frame's own named imports. -/
def Files.moduleRoots (files : Files) : Array String := Id.run do
  if (files.localImports || files.frames.isEmpty) && files.lexicalTexts.isEmpty then return #[]
  let mut roots := #[]
  for (file,_) in files.texts do
    let dir := (System.FilePath.mk file).parent.getD "."
    let owner := files.frames[file]?.bind (·.sourceModule)
    let root := if owner.isSome && files.dependencies.contains file then moduleRoot dir owner
      else (files.surfaceCaptures[file]?).elim dir fun c => labelRoot file c.entry
    if dir != root && !roots.contains root.toString then roots := roots.push root.toString
  return roots

/-- Keep exact texts and redirected imports together when checking freshness.
    An import can switch between two files already in the captured texts. -/
def Files.sourceSnapshot (files : Files) : Texts × Array (String × String) := Id.run do
  let mut aliases := files.aliases
  unless files.lexicalTexts.isEmpty do
    for (root,_) in files.texts do
      for (logical,path) in files.lexicalPaths root do
        if logical != path then aliases := aliases.push (logical,path)
  return (files.sourceTexts,aliases)

/-- Rebuild tracking includes symlink names as well as their current physical destinations. -/
def Files.sourcePaths (files : Files) : Array String := Id.run do
  let mut paths := files.aliases.map Prod.fst
  for (root,_) in files.texts do
    paths := paths.push root
    for (logical,path) in files.lexicalPaths root do
      paths := paths.push path
      if logical != path then paths := paths.push logical
  return paths

/-- Recover import rows, qualifiers and selected paths from the snapshot. -/
def Files.importsAt (files : Files) (file src : String) : Array (FileImport × String) :=
  let deps := files.dependencies.getD file []
  if deps.isEmpty then #[] else importBindings (fileImports src (files.declaredModule? file)) deps

private abbrev ImportBindings := List (String × Array (FileImport × String))

private def Files.moduleImports (files : Files) : ImportBindings :=
  files.texts.filterMap fun (file,src) =>
    let deps := files.dependencies.getD file []
    if (files.declaredModule? file).isNone && !deps.any (fun dep => (files.declaredModule? dep).isSome) then none
    else some (file,files.importsAt file src)

private structure ModuleNames where
  name : String
  own : FileNames
  exports : FileNames
  qualified : Bool

/-- Typed modules carry their own namespace. A bare value-module import
    exposes its original symbols throughout the file closure. If callers
    use only aliases, give the provider a namespace independent of the alias. -/
private def Files.moduleNames (files : Files) (imports : ImportBindings) :
    Std.HashMap String ModuleNames := Id.run do
  let mut aliasesOnly : Std.HashMap String Bool := {}
  for (_,rows) in imports do
    for (decl,dep) in rows do
      aliasesOnly := aliasesOnly.insert dep (decl.alias.isSome && aliasesOnly.getD dep true)
  let mut providers := {}
  for (file,src) in files.texts do
    let some qualified := aliasesOnly[file]? | continue
    let some unit := files.declaredModule? file | continue
    let name := Surface.Frame.moduleName file src
    let owner := if file == files.texts.head!.1 then none else
      match files.frames[file]? with
      | some p => p.sourceModule
      | none => if qualified then some name else none
    let (own,exports) := FileNames.ofModule unit (owner.elim "" FileNames.modulePrefix)
    providers := providers.insert file {name,own,exports,qualified := owner.isSome}
  return providers

/-- Resolve nominal identities before binding calls. The saved dependency
    order also reconstructs aliases on replay without consulting the disk. -/
def Files.bindFileNames (files : Files) : Except String Files := do
  if !files.names.isEmpty || (files.frames.isEmpty && files.surfaceModules.isEmpty) || files.dependencies.isEmpty then
    return files
  let imports := files.moduleImports
  let providers := files.moduleNames imports
  let exported := fun file => (providers[file]?).filter (·.qualified)
  let mut linked := files
  for (file,rows) in imports do
    let own := exported file
    if own.isNone && rows.isEmpty then continue
    let mut names : FileNames := {}
    for (decl,dep) in rows do
      if let some alias := decl.alias then
        let site := s!"{file}:{decl.line}"
        if names.imports.contains alias then throw s!"{site}: duplicate import qualifier '{alias}'"
        let some provider := providers[dep]? | throw s!"{site}: named import requires a Surface module"
        if !FileImport.isPath decl.name && provider.name != decl.name then
          throw s!"{site}: expected module '{decl.name}'"
        names := names.includeAs provider.exports (alias ++ ".")
        let path := relativeImport dep ((System.FilePath.mk file).parent.getD ".")
        names := {names with imports := names.imports.insert alias path}
      else if let some provider := exported dep then
        names := names.includeAs provider.exports ""
    if let some provider := own then names := names.includeAs provider.own ""
    if let some p := files.frames[file]? then
      for d in p.unit.declarations do
        if d.isPrivate || own.isNone then
          if let some proc := d.procedure then
            names := {names with procedures := names.procedures.erase (Targets.name proc.name)}
      let declarations := p.unit.declarations.map names.types.declaration
      let p := {p with unit := {p.unit with declarations}}
      linked := {linked with frames := linked.frames.insert file p}
    unless names.procedures.isEmpty && names.types.isEmpty && names.imports.isEmpty do
      linked := {linked with names := linked.names.insert file names}
  return linked

/-- Dependency-first components of the captured file graph. -/
def Files.importOrder (files : Files) : List (List String) :=
  let paths := (files.texts.map Prod.fst).toArray
  let ids := Std.HashMap.ofList paths.toList.zipIdx
  let graph := paths.map fun file => (files.dependencies.getD file []).filterMap fun dep => ids[dep]?
  (ControlFlow.components? graph).get!.map fun group => group.map (paths[·]!)

/-- Pair public import rows in a logical file with the resolved paths in the snapshot. -/
def Files.publicEdges (files : Files) : Reachable.Imports := Id.run do
  let mut edges : Reachable.Imports := {}
  for (file,src) in files.texts do
    let some deps := files.dependencies[file]? | continue
    unless Rows.any src publicImport && (files.declaredModule? file).isNone do continue
    for (dep,path) in importBindings (fileImports src none) deps do
      if dep.public_ then
        edges := edges.alter file (fun paths => some (path :: paths.getD []))
  return edges

def Files.exportedFiles (files : Files) (roots : List String) : Reachable.Paths :=
  if roots.isEmpty then {} else Reachable.visit files.publicEdges {} roots

def Files.publicImports (files : Files) : PublicImports :=
  let edges := files.publicEdges
  if edges.isEmpty then {} else .ofOrder edges {files with dependencies := edges}.importOrder

abbrev FamilyMap := Std.HashMap String Surface.Frame.DeclarationFamilies

def Files.availableFamilies (files : Files) : Except String FamilyMap :=
  files.texts.foldlM (init := {}) fun available (file,src) => do
    if Rows.any src Surface.Frame.FamilyDirective.defines then
      return available.insert file (← Surface.Frame.declarationFamilies file src)
    else return available

def Files.directFamilies (files : Files) (available : FamilyMap) (file : String)
    (external : Surface.Frame.DeclarationFamilies := {}) :
    Surface.Frame.DeclarationFamilies :=
  (files.dependencies.getD file []).foldl (init := external) fun families dep =>
    match available[dep]? with
    | none => families
    | some defs => families.union defs

/-- Index each declaration once. A name absent from the local and direct
    scopes visits only its candidate providers, using the same public edges
    as a short procedure name. -/
abbrev TemplateIndex := Std.HashMap String (List Surface.Frame.DeclarationFamily)

def templateIndex (available : FamilyMap) : TemplateIndex :=
  available.fold (fun byName _ defs =>
    defs.fold (fun idx n d => idx.insert n (d :: idx.getD n [])) byName) {}

private def exportedTemplates (imports : Reachable.Imports) (published : Thunk PublicImports)
    (candidates : Thunk TemplateIndex) (file : String) : Surface.Frame.PublishedTemplates :=
  let deps := imports.getD file []
  {candidates,visible := fun origin => origin != file && published.get.reexports deps origin}

/-- Share the candidate index and each lazy defining scope across all importing
    files. A policy at a family header can refer to a later declaration. -/
def Files.templateProviders (files : Files) (templates : Surface.Frame.DeclarationFamilies) (available : FamilyMap)
    (published : Thunk PublicImports := Thunk.mk fun _ => files.publicImports)
    (candidates := Thunk.mk fun _ => templateIndex available)
    (scopes := Thunk.mk fun _ => available.map fun file defs => Thunk.mk fun _ =>
      let exports := exportedTemplates files.dependencies published candidates file
      let scope : Surface.Frame.TemplateScope := ⟨files.directFamilies available file templates,exports⟩
      scope.extend defs) : String → Surface.Frame.PublishedTemplates :=
  let definitionMode? := fun (f : Surface.Frame.DeclarationFamily) => do
    let scope ← scopes.get[f.file]?
    f.definitionMode? scope.get
  fun file => {exportedTemplates files.dependencies published candidates file with definitionMode?}

abbrev Files.publishedTemplates (files : Files) (available : FamilyMap)
    (published : Thunk PublicImports := Thunk.mk fun _ => files.publicImports) :=
  files.templateProviders {} available published

def Files.importedFamilies (files : Files) (available : FamilyMap) (file : String)
    (templates : Surface.Frame.DeclarationFamilies := {})
    (published := files.templateProviders templates available) : Surface.Frame.TemplateScope :=
  ⟨files.directFamilies available file templates, published file⟩

end Vive.Source
