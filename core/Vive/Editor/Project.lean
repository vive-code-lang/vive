-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Physical
import Vive.Editor.Diagnostics
import Vive.Compiler.Package.Load
import Vive.Surface.Package.Signature

namespace Vive.Editor

open Lean (Json fromJson?)
open _root_.System (FilePath)
open Compiler.Package (SourceRequest Admitted PrivateNames privateNames)

/-- The manifest resolver supplies units in dependency order. It selects the
    same sources, implementations, features and archives as a command-line build. -/
structure PackageInput where
  request : SourceRequest
  dependencies : List String
  archive : Option Json
  deriving Lean.FromJson

/-- Module origins and physical linker names are different key spaces. -/
structure SymbolCatalog where
  symbols : Symbols := {}
  origins : Symbols := {}

/-- Named file imports are lexical even inside a manifest module. Keep the
    loader's selected paths and public symbols, including for raw procedures. -/
structure FileScope where
  names : Source.FileNames
  imports : Array (Source.FileImport × String)
  calls : Surface.Frame.Callables

structure PackageImage extends SymbolCatalog where
  unit : Compiler.Package.Unit
  api : List Json
  templates : Surface.Package.Templates := []
  templateBindings : Surface.Package.TemplateBindings := []
  admitted : Option Admitted := none
  docs : Std.HashMap String Document := {}
  privateIds : PrivateNames := {}
  moduleHeaders : Symbols := {}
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
  return {packages := ← IO.ofExcept ((JsonInput.parse result.stdout).bind fromJson?)}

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

/-- A dependency can provide a live document or only an archived location.
    Show archive errors on the open buffer and keep the original address. -/
def locate (r : SourceRequest) (active : List String) (deps : List PackageImage) (message : String) : IO String := do
  let files := locations r active
  let issue := Problem.inFiles files message
  let file := issue.file
  if file.isEmpty || !message.startsWith file then return message
  if file ∉ files then
    if let some doc := deps.findSome? (·.docs[file]?) then
      return doc.path ++ message.drop file.length
    if deps.any (fun d => d.unit.headers.any (·.file == some file) || d.templates.any (·.2.file == file)) then
      -- An archive has no range in the current buffer. Keep its address
      -- in the explanation and preserve the original classified notes.
      let where_ := s!"{file}:{issue.line}" ++ issue.column.elim "" (fun c => s!":{c}")
      let reason := (Surface.Frame.LocatedMessage.forFile message file).elim issue.message (·.reason)
      let parts := reason.splitOn "\n"
      return "\n".intercalate ((parts.headD reason ++ s!" ({where_})") :: parts.tail)
  let path := onDisk r file
  let target ← try pure (← Surface.ModuleGraph.overlayPath path).toString catch _ => pure path
  return target ++ message.drop file.length

/-- The instantiating module owns a private worker. Its header can
    still point into the source file that supplied the family. -/
def procedureSymbol (ids : PrivateNames) (issuer : String) (doc : Document)
    (d : Source.Declaration) (p : Source.Procedure) : Option (String × Symbol) := do
  let (id,c) ← (Surface.Frame.Callable.ofProcedure d.header p).toOption
  let source := d.sourceName?.getD id
  let key ← (if d.isPrivate then ids[(issuer,source)]? else some id)
  let n := short source
  let name := doc.frameName n c
  let ts ← doc.findProcedure name d.header.number d.header.column
  let sym := doc.frameSymbol name ts n (Surface.Driver.frameSignatureInfo {} n c)
  let sharedBody := d.header.file != some issuer
  return (key,{sym with sharedBody,worker? := if sharedBody then some key else none})

private def moduleSources (r : SourceRequest) (docs : Std.HashMap String Document)
    (files : Source.Files) : Symbols × Symbols := Id.run do
  let mut headers : Symbols := {}
  for (path,head) in files.preambles do
    if head.module?.isNone then continue
    let some doc := docs[documentKey r path]? | continue
    let some s := doc.moduleHeader? head | continue
    headers := headers.insert doc.path s
  let specs := {name := "",sources := r.sources} :: r.logicalModules.getD []
  let mut origins := {}
  for spec in specs do
    let key := label r spec.name
    let some doc := spec.files.findSome? (fun file => docs[documentKey r file]?) | continue
    let name := if spec.name.isEmpty then r.identity.takeWhile (· != '@') else spec.name
    let site := headers[doc.path]?
    let owner := {site.getD (doc.fileModule name) with target := key}
    origins := origins.insert key owner
    if site.isSome then headers := headers.insert doc.path owner
  return (origins,headers)

/-- Index definitions by the linker's physical identity. A caller's lexical
    qualifier is applied later, so two aliases still navigate to one body. -/
def catalog (a : Admitted) (docs : Std.HashMap String Document) : Symbols × PrivateNames := Id.run do
  let ids := privateNames a.product.image.members
  let mut symbols := {}
  let mut published : Surface.Frame.TypeNames := {}
  for (_,m) in a.sources.scope.modules do
    for (n,id) in m.nominals do published := published.insert id n
  for unit in a.modules do
    let issuer := unit.file.getD ""
    let scope := (a.sources.lexical.getD issuer {}).calls
    let types := published.insertMany (Surface.Driver.sourceTypeNames scope)
    for d in unit.declarations do
      let some doc := docs[d.header.file.getD ""]? | continue
      let nominal := Surface.Frame.TypeNames.declared? d
      let d := types.declaration d
      if let some p := d.procedure then
        if let some (key,sym) := procedureSymbol ids issuer doc d p then symbols := symbols.insert key sym
      else if let some n := Surface.Frame.TypeNames.declared? d then
        let some t := doc.typeSite? d n | continue
        let sym := doc.nominalSymbol t d
        let id := nominal.getD n
        symbols := symbols.insert id sym
  return (symbols,ids)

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
    scopes := scopes.insert (documentKey r path) ⟨names,imports,calls⟩
  return scopes

/-- Load an archive or check a source package under the active overlays. -/
def check (spec : PackageInput) (deps : List PackageImage) (old : Option PackageImage)
    (texts : Std.HashMap String String) : IO PackageImage := do
  if let some archive := spec.archive then
    let unit ← IO.ofExcept (Compiler.Package.decodeImage? archive)
    return {
      unit, api := modules ((archive.getObjVal? "logical").toOption.getD .null)
      templates := ← IO.ofExcept (fromJson? ((archive.getObjVal? "templates").toOption.getD (.arr #[])))
      templateBindings := ← IO.ofExcept (fromJson? ((archive.getObjVal? "templateBindings").toOption.getD (.arr #[])))
      symbols := archiveSymbols unit }
  let r := {spec.request with logicalImports := some (deps.flatMap (·.api)),
                              templateBindings := some (deps.flatMap (·.templateBindings)),
                              templateImports := some (deps.flatMap (·.templates))}
  let previous := ((old.bind (·.admitted)).map (·.product.cache)).getD []
  -- A live worker may replace an opaque table. Two packed suppliers
  -- of the same worker must agree on its original width and cells.
  let archives := deps.filter (·.admitted.isNone)
  if archives.length > 1 then
    discard <| IO.ofExcept <| Compiler.Package.unionBy (archives.flatMap (·.unit.headers))
      (fun h => h.file.getD "") fun h => h.declarations.filterMap fun d =>
        if d.words.head? == some "table" then some (d.words, d.body.map (·.words)) else none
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
  let (origins,moduleHeaders) := moduleSources r docs loaded.files
  let (symbols,privateIds) := catalog a docs
  return {
    unit := a.image, api := modules a.sources.logical, admitted := some a, docs
    templates := a.sources.templates, templateBindings := a.templateBindings
    symbols, privateIds, origins, moduleHeaders, fileScopes := fileScopes r loaded.files
    fileTypes := Surface.Driver.fileTypeNames loaded.files loaded.files.publicCalls
      (Surface.Package.frameTypeNames a.sources.scope.modules.values) }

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
        catch e => pure (.error (← locate r texts.keys deps e.toString))
    images := images.insert r.identity result
  return {project with images}

/-- Manifest paths key logical declarations. Client paths are the
    canonical filenames under which we captured those documents. -/
def documentAt (r : SourceRequest) (img : PackageImage) (path disk : String) :=
  (img.docs[documentKey r disk]?).any (·.path == path)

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

/-- Completion and navigation use the same exact names as the file reader.
    A dependency may supply a definition site or only an archived signature. -/
def fileIndex (doc : Document) (r : SourceRequest) (img : PackageImage)
    (scope : Option FileScope) (calls : Surface.Frame.Callables)
    (modules : Surface.Package.Scope) (catalog : SymbolCatalog) (docs : Std.HashMap String Document) : Index := Id.run do
  let types := img.fileTypes.insertMany (Surface.Driver.sourceTypeNames calls)
  let mut idx : Index := {doc,calls,modulePaths := moduleHeader img.moduleHeaders[doc.path]?,typeNames := types.bindings}
  let some sc := scope | return idx
  for (n,id) in sc.names.procedures do
    let some c := calls.find? n | continue
    -- A worker can be instantiated outside the package that owns its header.
    let info : Thunk Surface.Driver.SignatureInfo := Surface.Driver.frameSignatureInfo calls n c types
    let site := catalog.symbols[id]?.map (·.signature info) <|> do
      let source ← docs[c.origin.file.getD ""]?
      let name := source.frameName (short n) c
      let ts ← source.findProcedure name c.origin.number c.origin.column
      let key := img.privateIds.getD (documentKey r doc.path,n) id
      return {source.frameSymbol name ts name info with worker? := some key}
    idx := idx.add n (site.getD (({name := n,kind := .function} : Symbol).signature info))
  for (n,id) in sc.names.types.bindings do
    let sym := catalog.symbols.getD id {name := n,kind := .struct}
    idx := idx.add n sym
  for (entry,path) in sc.imports do
    let some alias := entry.alias | continue
    let key := modules.names.getD path path
    let other := (img.docs[documentKey r path]?).map fun d => img.moduleHeaders.getD d.path (d.fileModule entry.name)
    let fallback : Symbol := {
      name := alias, target := key, kind := .module
      presentation := .pure {detail := "module " ++ entry.name}}
    let sym := (catalog.origins[key]? <|> other).getD fallback
    idx := idx.importModule entry alias sym
  return idx

def index (doc : Document) (spec : PackageInput) (img : PackageImage) (deps : List PackageImage)
    (a : Admitted) : Index := Id.run do
  let file := documentKey spec.request doc.path
  let scope := img.fileScopes[file]?
  let calls := (a.sources.lexical[file]?.map (·.calls) <|> scope.map (·.calls)).getD {}
  let all := deps ++ [img]
  -- Preserve the first supplier's definition site over embedded copies.
  let names := (img :: deps).foldr (init := ({} : SymbolCatalog)) fun dep acc =>
    ⟨acc.symbols.insertMany dep.symbols,acc.origins.insertMany dep.origins⟩
  let documents := deps.foldl (init := img.docs) fun ds dep => ds.insertMany dep.docs
  let mut idx := fileIndex doc spec.request img scope calls a.sources.scope names documents
  idx := {idx with shapes := (a.sources.lexical.getD file {}).shapes}
  let keys := (scope.map (·.names)).getD {}
  let source? := a.sources.direct[file]?
  let prefixes := source?.elim #[] fun source => doc.headerNamespaces file source.headers source.expansion
  -- A public child header is published separately from its private workers.
  for p in img.unit.slices.map (·.source) ++ img.unit.members.map (·.signature) do
    let some s := img.symbols[p.name]? | do
      -- A lifted fragment worker has a body but no top-level symbol.
      if p.origin != file && (Core.sourceLine? p.location).any (·.1 == file) then
        idx := {idx with issued := idx.issued.insertIfNew p.origin {}}
      continue
    if ownsProcedure doc img p then idx := idx.add (short p.sourceName) s
    else if s.sharedBody && s.location.any (·.uri == doc.uri) then
      let names := idx.issued.getD p.origin {}
      idx := {idx with issued := idx.issued.insert p.origin (names.insert p.name s)}
  let worker := fun file name =>
    (all.findSome? fun dep => dep.privateIds[(file,name)]? <|>
      dep.fileScopes[file]?.bind (·.names.own.procedures[name]?)).getD name
  idx := {idx with files := documents.map fun _ d => d.path}
  for dep in all do
    if let some source := dep.admitted then
      idx := idx.frameTypes documents source.modules dep.unit.records file keys fun path =>
        (source.sources.direct[path]?).bind (·.expansion)
    else idx := idx.archiveTypes dep.unit.records file
  let inputs? := a.sources.lexical[file]?.bind (·.inputs?)
  let docs := fun key => documents[key]? <|> img.docs[documentKey spec.request key]?
  let imports := scope.elim #[] (·.imports)
  let declared := signatureNames (scope.elim {} (·.names)) (.mk fun _ =>
    all.flatMap fun dep => dep.fileScopes.toList.map fun (_,sc) => sc.names)
  idx := (privateHeaders idx img).bodyUses a.modules file (!prefixes.isEmpty) short
  idx := {idx with
    sites := idx.importLabels imports inputs? docs (source?.bind (·.expansion)) declared
    supplied := idx.suppliedSites a.modules documents (all.filterMap fun dep => dep.admitted.map (·.sources.direct))
      (fun s => (s.headers,s.expansion)) worker}
  let procs := img.unit.members.filterMap fun m => do
    let body ← m.body
    guard (ownsProcedure doc img body.decl || idx.issued.contains body.decl.origin)
    return {body.decl with sourceName := short body.decl.sourceName}
  return idx.frames procs prefixes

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
