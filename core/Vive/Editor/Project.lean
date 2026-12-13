-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Physical
import Vive.Editor.Diagnostics
import Vive.Compiler.Package.Load
import Vive.Surface.Package.Signature

namespace Vive.Editor

open Lean (Json fromJson?)
open _root_.System (FilePath)
open Compiler.Package (SourceRequest Admitted)

/-- The manifest resolver supplies units in dependency order. It selects the
    same sources, implementations, features and archives as a command-line build. -/
structure PackageInput where
  request : SourceRequest
  dependencies : List String
  archive : Option Json
  deriving Lean.FromJson

/-- One public module header, with import sites for each source file. -/
structure ModuleSource where
  symbol : Symbol
  imports : Std.HashMap String (Array Surface.ImportDecl) := {}

/-- Module origins and physical linker names are different key spaces. -/
structure SymbolCatalog where
  symbols : Symbols := {}
  origins : Std.HashMap String ModuleSource := {}

/-- Named file imports are lexical even inside a manifest module. Keep the
    loader's selected paths and public symbols, including for raw procedures. -/
structure FileScope where
  names : Source.FileNames
  imports : Array (Source.FileImport × String)
  calls : Surface.Frame.Callables
  braced : Bool

structure PackageImage extends SymbolCatalog where
  unit : Compiler.Package.Unit
  api : List Json
  templates : Surface.Package.Templates := []
  admitted : Option Admitted := none
  docs : Std.HashMap String Document := {}
  fileScopes : Std.HashMap String FileScope := {}
  fileTypes : Surface.Frame.TypeNames := {}

structure Project where
  packages : Array PackageInput
  images : Std.HashMap String (Except String PackageImage) := {}

namespace Project
open Identifier (short)

def load (args : Array String) : IO Project := do
  let script := (← IO.appDir) / "../../../tools/packages/editor.py"
  let python := (← IO.getEnv "VIVE_EDITOR_PYTHON").getD "python3"
  let result ← IO.Process.output {cmd := python,args := #["-I",script.toString] ++ args}
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  return {packages := ← IO.ofExcept ((Json.parse result.stdout).bind fromJson?)}

private def modules (logical : Json) := ((Surface.Package.jsonPairs logical).toOption.getD []).map Prod.snd

private def label (r : SourceRequest) (disk : String) := r.identity ++ "/" ++ disk

def documentKey (r : SourceRequest) (file : String) :=
  label r ((FilePath.mk r.directory / file).toString.drop (r.directory.length+1))

def onDisk (r : SourceRequest) (file : String) : String :=
  let local_ := if file.startsWith (r.identity ++ "/") then file.drop (r.identity.length+1) else file
  (FilePath.mk r.directory / local_).toString

def locations (r : SourceRequest) (active : List String) : List String :=
  let files := active ++ r.sources ++ r.logicalFiles ++ r.contract.toList ++ r.providers.flatMap fun (a,b) => [a,b]
  files.flatMap fun file => [file,documentKey r file,(FilePath.mk r.directory / file).toString]

/-- Resolve a package diagnostic to the same canonical name as the
    client's buffer. Preserve the address, code and reason after it. -/
def locate (r : SourceRequest) (active : List String) (message : String) : IO String := do
  let file := (Problem.inFiles (locations r active) message).file
  if file.isEmpty || !message.startsWith file then return message
  let path := onDisk r file
  let target ← try pure (← Surface.ModuleGraph.overlayPath path).toString catch _ => pure path
  return target ++ message.drop file.length

abbrev PrivateNames := Std.HashMap (String × String) String

/-- Recover each private worker's final linker identity by its source
    label and its pre-link name. -/
def privateNames (members : List Compiler.Package.Member) : PrivateNames :=
  members.foldl (init := {}) fun names member =>
    let p := member.signature
    if p.isPrivate then names.insert (p.origin,p.sourceName) p.name else names

def procedureKey (ids : PrivateNames) (d : Source.Declaration) (ident : String) : Option String :=
  if d.isPrivate then ids[(d.header.file.getD "",d.sourceName?.getD ident)]? else some ident

/-- Resolve a physical header at its source spelling, keyed by its
    package-linked identity, including the file of a private body. -/
def procedureSymbol (ids : PrivateNames) (doc : Document) (d : Source.Declaration) (p : Source.Procedure) : Option (String × Symbol) := do
  let (id,c) ← (Surface.Frame.Callable.ofProcedure d.header p).toOption
  let key ← procedureKey ids d id
  let n := short (d.sourceName?.getD id)
  let name := doc.frameName n c
  let ts ← doc.findProcedure name d.header.number d.header.column
  return (key,doc.frameSymbol name ts n (Surface.Driver.frameSignatureInfo {} n c))

private def moduleSources (r : SourceRequest) (docs : Std.HashMap String Document)
    (units : Array (String × Surface.ParsedModule)) : Std.HashMap String ModuleSource := Id.run do
  let parsed := Std.HashMap.ofList units.toList
  let mut origins := {}
  for spec in r.logicalModules.getD [] do
    let key := label r spec.name
    for file in spec.interface.toList ++ spec.surface.getD [] do
      let some doc := docs[documentKey r file]? | continue
      let header := (parsed[file]?).map fun p => (p.name,p.imports)
      let some (name,imports) := header <|> doc.frameHeader? | continue
      let src : ModuleSource := origins.getD key {symbol := {doc.moduleSymbol name with target := key}}
      origins := origins.insert key {src with imports := src.imports.insert doc.path imports}
  return origins

/-- Index definitions by the linker's physical identity. A caller's lexical
    qualifier is applied later, so two aliases still navigate to one body. -/
def catalog (r : SourceRequest) (a : Admitted) (docs : Std.HashMap String Document) : SymbolCatalog := Id.run do
  let ids := privateNames a.product.image.members
  let mut symbols := {}
  let mut published : Surface.Frame.TypeNames := {}
  for (_,m) in a.sources.scope.modules do
    for (n,id) in m.nominals do published := published.insert id n
  for unit in a.modules do
    let scope := (a.sources.lexical.getD (unit.file.getD "") {}).calls
    let types := published.insertMany (Surface.Driver.sourceTypeNames scope)
    for d in unit.declarations do
      let some doc := docs[d.header.file.getD ""]? | continue
      let nominal := Surface.Frame.TypeNames.declared? d
      let d := types.declaration d
      if let some p := d.procedure then
        if let some (key,sym) := procedureSymbol ids doc d p then symbols := symbols.insert key sym
      else if let some n := Surface.Frame.TypeNames.declared? d then
        let some t := doc.findName n d.header.number d.header.column | continue
        let sym := doc.symbol t .struct (String.intercalate " " d.nominalWords)
        let id := nominal.getD n
        symbols := symbols.insert id sym
  let mut units := #[]
  for spec in r.logicalModules.getD [] do
    if let some path := spec.interface then
      let some d := docs[documentKey r path]? | continue
      if let .ok parsed := Surface.parseModule path d.map.source .interface then
        units := units.push (path,parsed)
  if let some info := a.sources.index? then
    for unit in info.units do
      if let some p := unit.parsed then units := units.push (unit.disk,p)
  for (file,parsed) in units do
    let some doc := docs[documentKey r file]? | continue
    let .ok owner := a.sources.scope.module? parsed.name.text | continue
    let ctx : Surface.Package.Names := ⟨a.sources.scope,owner,file,a.sources.privateNames.getD file {}⟩
    for d in parsed.declarations do
      let id := ctx.local d.name.text
      let sym := declaration doc d
      -- A declaration in an interface offers a signature, while its body
      -- may be a physical procedure in another file.
      if symbols.contains id && d.value matches .function {body := .signature,..} then continue
      symbols := symbols.insert id sym
  return {symbols,origins := moduleSources r docs units}

/-- An archive supplies the checked contracts but has no navigable files. -/
private def archiveSymbols (unit : Compiler.Package.Unit) : Symbols := Id.run do
  let mut symbols := {}
  for file in unit.headers do
    for d in file.declarations do
      let some p := d.procedure | continue
      let .ok (id,c) := Surface.Frame.Callable.ofProcedure d.header p | continue
      let name := short (d.sourceName?.getD id)
      let sym : Symbol := {name,kind := .function}
      symbols := symbols.insert id (sym.signature (Surface.Driver.frameSignatureInfo {} name c))
  return symbols

private def fileScopes (r : SourceRequest) (files : Source.Files) : Std.HashMap String FileScope := Id.run do
  if files.names.isEmpty then return {}
  let mut scopes := {}
  for (path,text) in files.texts do
    let some names := files.names[path]? | continue
    let imports := if names.imports.isEmpty then #[] else files.importsAt path text
    let calls := (files.frameImports.getD path {}).calls
    scopes := scopes.insert (documentKey r path) ⟨names,imports,calls,(files.declaredModule? path).isSome⟩
  return scopes

/-- Load an archive or check a source package under the active overlays. -/
def check (spec : PackageInput) (deps : List PackageImage) (old : Option PackageImage)
    (texts : Std.HashMap String String) : IO PackageImage := do
  if let some archive := spec.archive then
    let unit ← IO.ofExcept (fromJson? archive)
    return {
      unit, api := modules ((archive.getObjVal? "logical").toOption.getD .null)
      templates := ← IO.ofExcept (fromJson? ((archive.getObjVal? "templates").toOption.getD (.arr #[])))
      symbols := archiveSymbols unit }
  let r := {spec.request with logicalImports := some (deps.flatMap (·.api)),
                              templateImports := some (deps.flatMap (·.templates))}
  let previous := ((old.bind (·.admitted)).map (·.product.cache)).getD []
  let units := deps.map (·.unit)
  let loaded ← Compiler.Package.loadSources r units (some texts)
  let a ← loaded.admit r units previous
  let mut docs := {}
  for path in a.paths do
    let canonical := (← Surface.ModuleGraph.overlayPath path).toString
    let text ← (texts[canonical]?).elim (IO.FS.readFile canonical) pure
    let key := documentKey r path
    let existing := (old.bind (·.docs[key]?)).filter (fun d => d.path == canonical && d.map.source == text)
    let doc := existing.getD (Document.parse canonical text)
    docs := docs.insert key doc
  return {
    unit := a.product.image, api := modules a.sources.logical, templates := a.sources.templates, admitted := some a, docs
    toSymbolCatalog := catalog r a docs, fileScopes := fileScopes r loaded.files
    fileTypes := Surface.Driver.fileTypeNames loaded.files loaded.files.publicCalls }

/-- A provider edit rechecks downstream packages. The compiler can reuse
    unchanged admission results from each package's preceding snapshot. -/
def refresh (project : Project) (texts : Std.HashMap String String) (changed : Option String) : IO Project := do
  let mut images := project.images
  let mut dirty : Std.HashSet String := {}
  for spec in project.packages do
    let r := spec.request
    let old := images[r.identity]?.bind Except.toOption
    if let some prior := old then
      if changed.any (fun path => !prior.docs.toList.any (·.2.path == path)) &&
          !spec.dependencies.any dirty.contains then continue
    dirty := dirty.insert r.identity
    let deps := spec.dependencies.mapM fun id => images.getD id (.error ("missing package " ++ id))
    let result ← match deps with
      | .error e => pure (.error e)
      | .ok deps => do
        try pure (.ok (← check spec deps old texts))
        catch e => pure (.error (← locate r texts.keys e.toString))
    images := images.insert r.identity result
  return {project with images}

/-- Manifest paths key logical declarations. Client paths are the
    canonical filenames under which we captured those documents. -/
def documentAt (r : SourceRequest) (img : PackageImage) (path disk : String) :=
  (img.docs[documentKey r disk]?).any (·.path == path)

def sourceUnit? (r : SourceRequest) (img : PackageImage) (doc : Document) (info : Surface.Package.SourceIndex) :=
  info.units.find? fun unit => unit.parsed.isSome && documentAt r img doc.path unit.disk && unit.contents == doc.map.source

private def context (r : SourceRequest) (img : PackageImage) (a : Admitted) (path : String) : Option Surface.Package.Names := do
  let sources := a.sources
  if let some info := sources.infos.find? (documentAt r img path ·.disk) then
    -- Surface admission uses the module's imports. Core instructions
    -- use the file's own import aliases.
    let owner ← if info.authoredSurface then (sources.scope.module? info.origin).toOption
      else (info.names sources.scope).toOption.map (·.owner)
    return ⟨sources.scope,owner,info.disk,sources.privateNames.getD info.disk {}⟩
  let m ← (r.logicalModules.getD []).find? (·.interface.any (documentAt r img path))
  let disk ← m.interface
  let owner ← (sources.scope.module? m.name).toOption
  return ⟨sources.scope,owner,disk,{}⟩

private def publicTypes (ctx : Surface.Package.Names) : Std.HashMap String String := Id.run do
  let mut names := {}
  for (_,m) in ctx.scope.modules do
    let qualifier := Surface.Package.reexportQualifier ctx.scope ctx.owner m
    for (n,d) in m.types do
      if d.isPublic then
        names := names.insert (Surface.Package.memberName m.package m.name n) (qualifier ++ "." ++ n)
  return names

def qualified (idx : Index) (ctx : Surface.Package.Names) (catalog : SymbolCatalog) : Index := Id.run do
  let calls := idx.calls
  let shown := (Surface.Package.frameTypeNames ctx.scope ctx.owner).insertMany idx.typeNames
  let origins := Thunk.mk fun _ => publicTypes ctx
  let mut idx := {idx with typeNames := shown.bindings, typeOrigin? := fun n => origins.get[n]?}
  -- Keep every global alias. The last spelling of a type becomes its label.
  let imports := ctx.owner.imports.toList.mergeSort fun a b => Surface.Driver.preferredSpelling a.1 b.1 == b.1
  let aliases := ("",ctx.owner.name) :: (ctx.owner.name,ctx.owner.name) :: imports
  for (alias,key) in aliases do
    let .ok m := ctx.scope.module? key | continue
    -- An archive can name a qualifier without supplying a definition site.
    let header := (catalog.origins[m.origin]?).map (·.symbol)
    let module_ := header.getD {
      name := m.name, target := m.origin, kind := .module
      presentation := .pure {detail := "module " ++ m.name}}
    idx := idx.qualifier alias (some module_)
    let names := m.order.toList ++ m.schemes.keys ++ m.core.keys ++ m.types.keys ++ m.nominals.keys
    for n in names do
      let target := if alias.isEmpty then n else alias ++ "." ++ n
      let id? := if let some id := m.nominals[n]? then some id else
        ((ctx.resolve (Surface.Package.textToken target)).toOption.map (·.text))
      let some id := id? | continue
      if m.types.contains n then idx := {idx with typeNames := idx.typeNames.insert id target}
      let kind := if m.types.contains n || m.nominals.contains n then Lean.Lsp.SymbolKind.struct else .function
      let sym := catalog.symbols.getD id {name := n, kind, presentation := .pure {detail := target}}
      let sym := if let some f := m.members[n]? then
        let sig := Surface.Package.callableInfo m f.name f.params f.result #[] f.effects
        sym.signature (.pure {sig with name := target})
        else if let some c := calls.find? target then
          sym.signature (Surface.Driver.frameSignatureInfo calls target c shown)
        else sym
      idx := idx.add target sym
  let authored := (catalog.origins[ctx.owner.origin]?).bind (·.imports[idx.doc.path]?)
  let entries := authored.getD (idx.doc.coreImports (Source.fileImports idx.doc.map.source none))
  return {idx with locals := idx.importSites entries}

def ownsProcedure (doc : Document) (img : PackageImage) (p : Core.Proc) :=
  (img.docs[p.origin]?).any (·.path == doc.path)

def privateHeader? (doc : Document) (img : PackageImage) (p : Core.Proc) : Option (String × Symbol) := do
  guard (p.isPrivate && ownsProcedure doc img p)
  let s ← img.symbols[p.name]?
  return (short p.sourceName,s)

/-- A private body in this file takes precedence over a public name
    supplied by a different file. -/
def privateHeaders (idx : Index) (img : PackageImage) : Index :=
  let globals := img.unit.members.foldl (init := idx.globals) fun tab member =>
    if let some (n,s) := privateHeader? idx.doc img member.signature then tab.insert n s else tab
  {idx with globals}

/-- A linked module member has a short spelling only in its own module
    or a file that opened it. An unrelated provider cannot shadow it. -/
private def moduleMember (img : PackageImage) (p : Core.Proc) :=
  p.linkageOrigin.isSome || (p.name != p.sourceName && (img.fileScopes[p.origin]?).any (·.braced))

private def fileIndex (doc : Document) (r : SourceRequest) (img : PackageImage)
    (scope : Option FileScope) (calls : Surface.Frame.Callables) : Index :=
  let locals := scope.elim #[] fun sc =>
    fileModules doc sc.imports (fun path => img.docs[documentKey r path]?) sc.braced
  let types := img.fileTypes.insertMany (Surface.Driver.sourceTypeNames calls)
  let bind := fun (tab : Symbols) n id =>
    match img.symbols[id]?, calls.find? n with
    | some sym, some c => tab.insert n (sym.signature (Surface.Driver.frameSignatureInfo calls n c types))
    | _, _ => tab
  let globals := scope.elim {} fun sc =>
    let opened := sc.names.opened.fold (fun tab n target => target.symbol?.elim tab (bind tab n)) {}
    sc.names.procedures.fold bind opened
  {doc,calls,locals,globals,typeNames := types.bindings}

def frameIndex (doc : Document) (spec : PackageInput) (img : PackageImage) (deps : List PackageImage)
    (a : Admitted) (disk : String) : Index := Id.run do
  let file := label spec.request disk
  let scope := img.fileScopes[file]?
  let calls := (a.sources.lexical[file]?.map (·.calls) <|> scope.map (·.calls)).getD {}
  let mut idx := fileIndex doc spec.request img scope calls
  let mut names : SymbolCatalog := {}
  let all := deps ++ [img]
  for dep in all do
    names := ⟨names.symbols.insertMany dep.symbols,names.origins.insertMany dep.origins⟩
    idx := {idx with files := idx.files.insertMany (dep.docs.map fun _ d => d.path)}
    -- A public child header is published separately from its private workers.
    for p in dep.unit.slices.map (·.source) ++ dep.unit.members.map (·.signature) do
      if p.isPrivate then
        let name := short p.sourceName
        unless p.grants ⟨file,some file⟩ && (calls.find? name).any (·.modulePath == some p.origin) do continue
      else if moduleMember dep p && !ownsProcedure doc dep p then continue
      let some s := dep.symbols[p.name]? <|> dep.symbols[p.sourceName]? | continue
      idx := idx.add (short p.sourceName) s
  if let some ctx := context spec.request img a doc.path then idx := qualified idx ctx names
  for dep in all do
    if let some source := dep.admitted then
      idx := idx.frameTypes dep.docs source.modules dep.unit.records file
    else idx := idx.archiveTypes dep.unit.records file
  idx := (privateHeaders idx img).methodUses a.modules file
  let procs := img.unit.members.filterMap fun m => do
    let body ← m.body
    let p := body.decl
    guard (ownsProcedure doc img p && (p.sourceSlots.isEmpty || !p.childWindows.isEmpty))
    return {p with sourceName := short p.sourceName}
  let prefixes := (a.sources.direct[file]?).elim #[] fun source =>
    headerNamespaces file source.headers source.expansion
  return idx.frames procs prefixes

def index (doc : Document) (spec : PackageInput) (img : PackageImage) (deps : List PackageImage)
    (a : Admitted) : Index := Id.run do
  let disk := doc.path.drop (spec.request.directory.length+1)
  let mut idx := frameIndex doc spec img deps a disk
  let some info := a.sources.index? | return idx
  let some unit := sourceUnit? spec.request img doc info | return idx
  let some parsed := unit.parsed | return idx
  let privateNames := a.sources.privateNames.getD unit.disk {}
  for decl in parsed.declarations do
    idx := idx.noteBody decl
    if privateNames.contains decl.name.text || !idx.globals.contains decl.name.text then
      idx := idx.add decl.name.text (declaration doc decl)
  return idx.scalarLocals (info.functions.filter (·.path == unit.disk))

def index? (project : Project) (doc : Document) : Option Index := Id.run do
  for spec in project.packages do
    let some result := project.images[spec.request.identity]? | continue
    match result with
    | .error e =>
      if doc.path.startsWith (spec.request.directory ++ "/") then return some {doc,error := some e}
    | .ok img =>
      let some a := img.admitted | continue
      unless img.docs.toList.any (·.2.path == doc.path) do continue
      let deps := spec.dependencies.filterMap fun id => project.images[id]?.bind Except.toOption
      return some (index doc spec img deps a)
  return none

end Project
end Vive.Editor
