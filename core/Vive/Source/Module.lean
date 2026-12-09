-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
import Vive.ControlFlow.Forest
import Vive.Source.ValueContracts
import Vive.Surface.Frame.Family
import Vive.Source.FileNames
import Vive.Source.Reachable
import Vive.Source.InputGroups

namespace Vive.Source

open Bodies (logicalHead)

/-- A candidate physical row that requests declaration or fragment expansion. -/
def familyHead (s : Substring) :=
  (Surface.Frame.hasCodeLookup s || Source.projectedCollection s || Bodies.selectsInstructions s) || Surface.Frame.FamilyDirective.any s

/-- Plain files avoid signature collection. A logical procedure can call a
    later definition, so bind its frame before lowering its body. -/
def needsFrameImports (s : String) (includeValues := false) : Bool := Rows.any s fun row =>
  RowHead.begins row ["codes"] || Headers.numericTableHead row ||
  logicalHead row || Headers.indentedHead row || familyHead row || Bodies.isHeaderDirective row || (Braced.starts row &&
    (includeValues || lineTokens row == ["surface","frame","{"]))

def directRequest (text : String) (scope : Surface.Frame.TemplateScope) :=
  scope.published.rule?.isSome && Rows.any text Bodies.logicalHead &&
    Rows.any text (Surface.Frame.FamilyFragment.Direct.possible scope)

def expandFrame (file : Option String) (source : String) (families : Surface.Frame.TemplateScope := {})
    (codes : Surface.Frame.Codes := {}) : Except String (Option Surface.Frame.Expansion) :=
  if Rows.any source familyHead || directRequest source families then do
    let expanded ← Surface.Frame.expandFamilies (file.getD "<source>") source families codes
    let localFamilyFile := file.filter fun path => !families.direct.fold (fun conflict _ family => conflict || family.file == path) false
    return expanded.map fun e => {e with localFamilyFile}
  else pure none

/-- The lexical interface needed to elaborate a logical procedure. Types and
    call modes come from the same captured sources, including package replay. -/
structure FrameInterface where
  inputs? : Option InputTemplates := none
  calls : Surface.Frame.Callables := {}
  shapes : Surface.Frame.RecordShapes := {}
  tables : Surface.Frame.Tables := {}
  codes : Surface.Frame.Codes := {}
  families : Surface.Frame.DeclarationFamilies := {}
  published : Surface.Frame.PublishedTemplates := {}
  deriving Inhabited

def FrameInterface.templates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  ⟨env.families,env.published⟩

/-- A published input group and a declaration family can share a name. -/
def templateName? (key : String) (d : Surface.Frame.DeclarationFamily) : Option String := do
  let name ← if d.inputs?.isSome then
      (key.dropPrefix? (Surface.Frame.Logical.publicKey "")).map Substring.toString
    else some key
  guard (Surface.validName name)
  return name

def FrameInterface.inputTemplates (env : FrameInterface) : Surface.Frame.TemplateScope :=
  env.inputs?.elim {} fun groups => groups.imports.extend groups.own

def FrameInterface.ownInputs (env : FrameInterface) : Surface.Frame.DeclarationFamilies :=
  env.inputs?.elim {} (·.own)

def FrameInterface.importFields (env provider : FrameInterface) : FrameInterface :=
  {inputs? := env.inputs?, calls := env.calls,
   codes := env.codes.includeDirect provider.codes,
   shapes := env.shapes.includeDirect provider.shapes,
   tables := provider.tables.fold (fun m n rows => m.insert n rows) env.tables,
   families := env.families.union provider.families,
   published := env.published}

def FrameInterface.includeProvider (env provider : FrameInterface) : FrameInterface :=
  let calls := env.calls.withLocals provider.calls
  let env := env.importFields provider
  {env with calls, shapes := env.shapes.withChildNames (calls.childNames provider.calls)}

abbrev Origins (α : Type) := Std.HashMap String (String × α)
abbrev CodeOrigins := Origins Surface.Frame.CodeGroup
abbrev RowOrigins := Std.HashMap String (List (String × Surface.Frame.NamedRows))

def RowOrigins.addProvider (index : RowOrigins) (file : String) (provider : FrameInterface) : RowOrigins :=
  provider.codes.staticTables.fold (fun acc name rows => acc.insert name ((file,rows)::acc.getD name [])) index

/-- A diamond reaches one authored table. Distinct visible providers
    sharing a collection name are diagnosed by the selection. -/
private def visibleRows? (providers : List (String × α)) (paths : Thunk Reachable.Paths)
    (resolve : α → Option Surface.Frame.NamedRows) : Option Surface.Frame.NamedRows :=
  providers.foldl (fun found (file,t) =>
    if paths.get.contains file then Surface.Frame.NamedRows.merge? found (resolve t) else found) none

def RowOrigins.lookup? (index : RowOrigins) (paths : Thunk Reachable.Paths) (name : String) :=
  visibleRows? (index.getD name []) paths some

private def Origins.lookup? (origins : Origins α) (paths : Thunk Reachable.Paths)
    (name : String) : Option α := do
  let (origin,value) ← origins[name]?
  guard (paths.get.contains origin)
  return value

def CodeOrigins.addProvider (origins : CodeOrigins) (file : String) (provider : FrameInterface) : CodeOrigins :=
  provider.codes.direct.fold (fun index name group => index.insert name (file,group)) origins

/-- Gather the direct imports of one file. Resolve a code family from a
    transitive provider on demand, sharing the call resolver's lazy path set. -/
def FrameInterface.importProviders (calls : Surface.Frame.Callables) (deps : List String)
    (headers : Std.HashMap String FrameInterface) (origins : CodeOrigins) (paths : Thunk Reachable.Paths) :
    FrameInterface :=
  let env := deps.foldl (fun scope dep => scope.importFields (headers.getD dep {})) {calls}
  if !origins.isEmpty && !deps.isEmpty then
    let indirect := origins.lookup? paths
    {env with codes := {env.codes with indirect := some indirect}}
  else env

/-- Already parsed module headers supply the same lexical information as the
    line-oriented declaration pass, including forward references. -/
def FrameInterface.ofModule (m : Module) (exportedOnly := false) : Except String FrameInterface := do
  let mut calls := {}
  let mut shapes := {}
  let mut tables := {}
  let mut codes : Surface.Frame.Codes := {}
  for d in m.declarations do
    let mut d := d
    if d.header.words.head? == some "codes" then
      d ← Surface.Frame.CodeColumns.qualify d id
      let (updated,group) ← Surface.Frame.CodeColumns.declare codes d
      let _ ← Surface.Frame.CodeColumns.header group d id
      codes := updated
    calls := (calls.withType d).withImplementation d
    if let some p ← d.procedure? then
      let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
      calls := calls.declare name c exportedOnly d.peer?
    if exportedOnly then
      shapes ← Headers.importShape shapes d
      if d.isPrivate then continue
    else shapes := shapes.declare d
    codes := (codes.includeTable d).includeVariant d.header
    for (name,kind) in ← Surface.Frame.CodeColumns.tables d do tables := tables.insert name kind
    if NumericTables.starts d.words then
      tables ← NumericTables.declare tables d
    else if let ["table",n,_] := d.words then
      unless tables.contains n do tables := NumericTables.bind tables d
  return {calls,shapes,tables,codes}

private def readFrameModule (path source : String) (file : Option String) :
    Except String (String × Surface.Frame.Pending) := do
  let (name,places,_) ← frameWithValues path source file
  return (name,places)

private def lowerFrame (p : Surface.Frame.Pending) (path : String) (imports : FrameInterface := {}) :
    Except String Module := do
  let env := imports.includeProvider (← FrameInterface.ofModule p.unit)
  let calls := env.calls.indexProviders
  let mut declarations := #[]
  let mut helpers : Surface.GeneratedHelpers := {}
  for d in p.unit.declarations do
    let body? := p.bodies[(d.header.number,d.header.column)]?
    let group ← match body? with
      | none =>
        if d.words.head? == some "codes" then do
          let d ← Surface.Frame.CodeColumns.qualify d id
          Surface.Frame.CodeColumns.elaborate env.codes d id
        else if NumericTables.starts d.words then NumericTables.expand d
        else Surface.Frame.elaborateDeclaration env.calls env.shapes d
      | some body =>
        Surface.Frame.lower path p.unit.file d body.tokens body.logical (members := body.members)
          (shapes := env.shapes) (calls := calls) (tables := env.tables)
    let (seen,group) := if body?.isSome then helpers.collect group else (helpers,group)
    helpers := seen
    declarations := declarations ++ group
  return {p.unit with declarations}

/-- The logical declarations and their bodies share an expansion and line
    numbering. Keep their parsed headers until the bodies have been lowered. -/
structure FrameSource where
  localNames : LocalNames.Scope := {}
  expansion : Option Surface.Frame.Expansion := none
  headers : Bodies.Headers := {}
  interfaces : Bodies.Interfaces := {}
  scope : FrameInterface := {}
  privateTables : Surface.Frame.Tables := {}
  privateCases : Surface.Frame.Codes := {}
  deriving Inhabited

/-- Only the defining file can name its private cases. Imported interfaces
    and archived module headers expose the public families. -/
def FrameSource.localScope (s : FrameSource) : FrameInterface :=
  if s.privateCases.direct.isEmpty then s.scope
  else {s.scope with codes := s.privateCases.includeDirect s.scope.codes}

def frameHeaders (source : String) (file : Option String) (exportedOnly := false)
    (bindings : HeaderBindings := {}) (locate : Line → Line := id)
    (imported : Surface.Frame.Codes := {}) : Except String FrameSource := do
  let hidden := Comments.hidden source
  let localNames ← LocalNames.read file source hidden bindings.types
  let types := bindings.types.insertMany localNames.types
  let ctx : Headers.Context := {bindings with file,exportedOnly,types,owned := localNames.owned,locate,hidden,imported}
  let out ← Rows.foldM source ctx.step {} ctx.initial
  let s := out.scope
  let calls := {s.calls with nominals := localNames.types, localTargets := localNames.targets}
  let scope : FrameInterface := {calls,shapes := s.shapes,tables := s.tables,codes := s.codes}
  return {localNames, headers := out.headers,interfaces := out.interfaces,scope,privateTables := s.privateTables,
          privateCases := s.privateCases}

/-- Map locations in expanded source back to the originating file or template. -/
def locateDeclaration (expanded : Surface.Frame.Expansion) (d : Declaration) : Declaration :=
  let locate := expanded.locate
  let template := (expanded.site? d.header.number).bind (·.file)
  {d with header := locate d.header, body := d.body.map locate,
          localHeader? := if template.isNone || template == expanded.localFamilyFile then d.localHeader? else none}

def expandedHeaders (source : String) (file : Option String) (exportsOnly : Bool)
    (bindings : HeaderBindings) (expanded : Except String (Option Surface.Frame.Expansion))
    (imported : Surface.Frame.Codes) : Except String FrameSource := do
  let expansion ← expanded
  let some e := expansion | return ← frameHeaders source file exportsOnly bindings id imported
  let parsed ← (frameHeaders e.source file exportsOnly bindings id imported).mapError (e.locateError file)
  let calls := parsed.scope.calls.mapOrigins e.locate
  let codes := parsed.scope.codes.mapOrigins (locateDeclaration e)
  return {parsed with expansion, scope := {parsed.scope with calls,codes}}

def prepareFrame (source : String) (file : Option String)
    (families : Surface.Frame.TemplateScope) (exportsOnly := false)
    (bindings : HeaderBindings := {}) (codes : Surface.Frame.Codes := {}) : Except String FrameSource :=
  expandedHeaders source file exportsOnly bindings (expandFrame file source families codes) codes

private def FrameInterface.permit (env : Thunk (Option FrameInterface)) : Surface.Frame.StatementRule :=
  fun qualifier name => env.get.any fun e => e.calls.permitsFragment e.shapes qualifier name

def FrameInterface.bodyTemplates (imports : FrameInterface) (source : String) (file : Option String) :=
  let templates := imports.templates
  let env := Thunk.mk fun _ =>
    (prepareFrame source file templates false {inputs? := imports.inputs?} imports.codes).toOption.map fun prepared =>
      let scope := imports.includeProvider prepared.localScope
      {scope with calls := scope.calls.indexProviders}
  templates.withRule (some (FrameInterface.permit env))

def hasEmbedded (src : String) :=
  Rows.any src Braced.starts

def bodyContext (file : Option String) (imports : FrameInterface) (prepared : FrameSource) (retain : Bool) : Bodies.Context :=
  let interface := imports.includeProvider prepared.localScope
  let tables := prepared.privateTables.fold (fun m n t => m.insert n t) interface.tables
  {file,headers := prepared.headers,interfaces := prepared.interfaces,calls := interface.calls.indexProviders,
   tables,codes := interface.codes,retain,sites := prepared.expansion.map (·.sites) |>.getD #[],
   surfaceNotes := prepared.expansion.isSome || !prepared.headers.isEmpty || !prepared.interfaces.isEmpty}

def FrameInterface.knowsType (s : FrameInterface) (name : String) : Bool :=
  s.calls.knowsType name || (s.shapes.lookup? name).isSome

def FrameSource.checkNames (prepared : FrameSource) (imports : FrameInterface) : Except String Unit :=
  let hasCall := fun name => prepared.scope.calls.contains name || imports.calls.contains name
  let hasCode := fun name => (prepared.scope.codes.group? name).isSome || (imports.codes.group? name).isSome
  prepared.localNames.check imports.knowsType hasCall hasCode

/-- Child projections use the imported layout and the current file's
    names for the nested record. -/
def Bodies.Context.initialShapes (ctx : Bodies.Context) (imports : FrameInterface) (prepared : FrameSource) :=
  imports.shapes.withChildNames (ctx.calls.childNames prepared.scope.calls)

def coreBodies (source : String) (file : Option String) (imports : FrameInterface)
    (prepared : FrameSource) (retain : Bool) : Except String (Module × Embedded) := do
  prepared.checkNames imports
  let ctx := bodyContext file imports prepared retain
  ctx.read source (ctx.initialShapes imports prepared)

/-- Recover Surface blocks while they still carry tokens or authored text. -/
def embeddedBodies (source file : String) (scope : FrameInterface) : Except String (Module × Embedded) := do
  let prepared ← frameHeaders source (some file) false ⟨scope.calls.nominals,scope.inputs?⟩ id scope.codes
  coreBodies source (some file) scope prepared true

def parseCore (source : String) (file : Option String := none) (imports : FrameInterface := {})
    (prepared? : Option FrameSource := none) : Except String Module := do
  let prepared ← match prepared? with
    | some p => pure p
    | none =>
      if needsFrameImports source then
        prepareFrame source file (imports.bodyTemplates source file) false {inputs? := imports.inputs?} imports.codes
      else pure {}
  if let some expanded := prepared.expansion then
    let (m,_) ← (coreBodies expanded.source file imports prepared false).mapError (expanded.locateError file)
    return {m with declarations := m.declarations.map (locateDeclaration expanded)}
  Prod.fst <$> coreBodies source file imports prepared false

def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

abbrev Texts := List (String × String)

/-- Replaying an edited header needs the original imports. The body scope
    also includes local tables whose expanded line numbers may differ. -/
structure ReaderInputs where
  bindings : String → HeaderBindings
  imports : Std.HashMap String Surface.Frame.Codes

structure Files where
  texts : Texts := []
  dependencies : Std.HashMap String (List String) := {}
  /-- Requested paths that resolved to a different physical source or implementation. -/
  aliases : Array String := #[]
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

/-- Rebuild tracking includes symlink names as well as their current physical destinations. -/
def Files.sourcePaths (files : Files) : Array String := Id.run do
  let mut paths := files.aliases
  for (root,_) in files.texts do
    paths := paths.push root
    let some capture := files.surfaceCaptures[root]? | continue
    let dir := (System.FilePath.mk root).parent.getD "."
    for (label,path) in capture.logicalFiles do
      paths := paths.push path
      let logical := (dir / label).toString
      if logical != path then paths := paths.push logical
  return paths

/-- Build-selected implementations retain their own canonical origin and import directory. -/
abbrev Implementations := Std.HashMap String String

structure Snapshot extends Files where
  seen : Std.HashSet String := {}

def Snapshot.resolve (input : Snapshot) (choices : Implementations)
    (requested : System.FilePath) (site : Option String) : IO (Snapshot × System.FilePath) := do
  let physical ← readAt requested site (Surface.ModuleGraph.overlayPath requested)
  let selected := (choices[physical.toString]?).elim physical System.FilePath.mk
  if requested == selected then return (input, selected)
  return ({input with aliases := input.aliases.push requested.toString}, selected)

def isSurface (text : String) := Surface.Preamble.value text

/-- Recognize physical and indented declarations. Incomplete scalar input
    still belongs to the scalar parser for source-local diagnostics. -/
def isPhysicalSource (text : String) : Bool :=
  Surface.Frame.isModule text || (!isSurface text && Rows.any text fun row =>
    logicalHead row || Headers.indentedHead row || familyHead row || (row.trimRight.toString.endsWith ".vive") ||
    fileGroupDirective row || Bodies.isPlaceDeclaration row || Bodies.isHeaderDirective row ||
    Headers.physicalHeads.any (RowHead.begins row))

private def lowerGraph (graph : Surface.ModuleGraph) : Except String Surface.Frontend.LinkedModule := do
  (← Surface.Frontend.admit graph).lowerLinked

/-- The pure reader handles standalone text and replay snapshots. File loading also
    supplies all lexical imports captured by the filesystem reader. -/
def parse (source : String) (file : Option String := none) : Except String Module := do
  if Surface.Frame.isModule source then
    let path := file.getD "<source>"
    let (_,frame) ← readFrameModule path source file
    return ← lowerFrame frame path
  if isSurface source then
    let path := file.getD "<source>"
    let parsed ← Surface.parseModule path source
    return (← lowerGraph (Surface.ModuleGraph.single path source parsed)).unit
  parseCore source file

/-- File paths start beside the caller. Dotted names start at its module root.
    Both use the same standard library search as the lexical reader. -/
private def moduleFile (path : System.FilePath) (owner : Option String) (name : String)
    (supplied : Std.HashMap String String) : IO String := do
  let dir := path.parent.getD "."
  if name.endsWith ".vive" || name.contains '/' then
    if let some std ← Surface.ModuleGraph.bundledFile name (dir / name) supplied then
      return relativeImport std dir
    return name
  let mut root := dir
  if let some mod := owner then
    for part in (mod.splitOn ".").reverse.drop 1 do
      if root.fileName != some part then break
      root := root.parent.getD "."
  let file := (name.replace "." "/") ++ ".vive"
  let target := root / file
  let bundled ← Surface.ModuleGraph.bundledFile file target supplied
  return relativeImport (bundled.getD target) dir

def Snapshot.fetch (path : System.FilePath) (supplied : Std.HashMap String String) (site : Option String) : IO String :=
  match supplied[path.toString]? with
  | some text => pure text
  | none => readAt path site do
    let data ← readRegularFile path
    let some text := String.fromUTF8? data | throw (IO.userError "source must be UTF-8")
    pure text

def siblingFile (name : String) : Bool :=
  name.endsWith ".vive" && (System.FilePath.mk name).fileName == some name

/-- A captured brace module has already visited its import graph. A
    physical or framed unit supplies its ordinary import declarations. -/
def Snapshot.parseImports (path : System.FilePath) (base : Snapshot) (source : String)
    (supplied : Std.HashMap String String) : IO (Snapshot × Array FileImport) := do
  let mut input := base
  if !input.frames.contains path.toString && (isSurface source || Surface.Frame.explicitModule source) then
    let graph ← Surface.ModuleGraph.load path none (supplied.insert path.toString source)
    let mut docs := input.lexicalTexts
    for u in graph.modules.extract 1 graph.modules.size do docs := docs.insert u.path u.source
    if graph.frames.isEmpty then
      let m ← IO.ofExcept (lowerGraph graph)
      return ({input with lexicalTexts := docs, surfaceModules := input.surfaceModules.insert path.toString m,
                          surfaceCaptures := input.surfaceCaptures.insert path.toString graph.capture},#[])
    let (_,m,_) ← IO.ofExcept (frameGraph graph)
    input := {input with frames := input.frames.insert path.toString m}
    if graph.modules.size > 1 then
      input := {input with lexicalTexts := docs, surfaceCaptures := input.surfaceCaptures.insert path.toString graph.capture}
  let imports := fileImports source (input.frames[path.toString]?.map (·.unit))
  let localImports := input.localImports && imports.all (fun dep => siblingFile dep.name)
  return ({input with localImports},imports)

open scoped Vive.Analysis.IOOrder in
def Snapshot.visit (path : System.FilePath) (prior : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (site : Option String := none) : IO Snapshot := do
  if prior.seen.contains path.toString then return prior
  let source ← Snapshot.fetch path supplied site
  let base := {prior with seen := prior.seen.insert path.toString, texts := (path.toString, source) :: prior.texts}
  let (initial,imports) ← Snapshot.parseImports path base source supplied
  let frame := initial.frames[path.toString]?
  let mut input := initial
  for dep in imports do
    let file ← moduleFile path (frame.bind (·.sourceModule)) dep.name supplied
    let target := (path.parent.getD ".") / file
    let atLine := some s!"{path}:{dep.line}"
    let (resolved,child) ← input.resolve choices target atLine
    let deps := resolved.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
    input ← Snapshot.visit child {resolved with dependencies := deps} supplied choices atLine
  return input
partial_fixpoint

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

/-- Resolve nominal identities before binding calls. The saved dependency
    order also reconstructs aliases on replay without consulting the disk. -/
def Files.bindFileNames (files : Files) : Except String Files := do
  if !files.names.isEmpty || files.frames.isEmpty then return files
  let roots := Std.HashSet.ofList (files.dependencies.toList.flatMap Prod.snd)
  let mut exported : Std.HashMap String FileNames := {}
  for (file,p) in files.frames do
    let some mod := p.sourceModule | continue
    if roots.contains file && file != files.texts.head!.1 then
      let qualifier := FileNames.modulePrefix mod
      exported := exported.insert file (FileNames.exports p.unit qualifier)
  let mut linked := files
  for (file,src) in files.texts do
    let deps := (files.dependencies.getD file []).reverse
    unless exported.contains file || deps.any (fun p => (files.declaredModule? p).isSome) do continue
    let mut names : FileNames := {}
    for decl in fileImports src (files.declaredModule? file), dep in deps do
      if let some alias := decl.alias then
        let site := s!"{file}:{decl.line}"
        if names.imports.contains alias then throw s!"{site}: duplicate import qualifier '{alias}'"
        let some unit := files.declaredModule? dep | throw s!"{site}: named import requires a Surface module"
        let provider := (exported[dep]?).getD (FileNames.exports unit "")
        names := names.includeAs provider (alias ++ ".")
        if !decl.name.endsWith ".vive" then
          unless (← Surface.Frame.moduleName dep (files.texts.lookup dep).get!) == decl.name do
            throw s!"{site}: expected module '{decl.name}'"
        let path := relativeImport dep ((System.FilePath.mk file).parent.getD ".")
        names := {names with imports := names.imports.insert alias path}
      else if let some provider := exported[dep]? then
        names := names.includeAs provider ""
    if let some own := exported[file]? then names := names.includeAs own ""
    if let some p := files.frames[file]? then
      for d in p.unit.declarations do
        if d.isPrivate || !exported.contains file then
          if let some proc := d.procedure then
            names := {names with procedures := names.procedures.erase (Targets.name proc.name)}
      let declarations := p.unit.declarations.map names.types.declaration
      let p := {p with unit := {p.unit with declarations}}
      linked := {linked with frames := linked.frames.insert file p}
    unless names.procedures.isEmpty && names.types.isEmpty && names.imports.isEmpty do
      linked := {linked with names := linked.names.insert file names}
  return linked

/-- Collect the named rows before generating declarations. The header pass
    checks the export and lookup options separately. -/
def codeHeaders (file : String) (rows : Array Headers.HeaderRow) (needed : String → Bool)
    (expansion : Option Surface.Frame.Expansion := none) : Surface.Frame.Codes :=
  let hidden := Thunk.mk fun _ => Comments.hidden rows[0]!.slice.str
  let initial : Surface.Frame.Codes × Surface.Frame.ColumnTypes := ({},{})
  let index := rows.foldl (init := initial) fun state r => Id.run do
    let words := lineTokens r.slice
    if staticTable r.slice && !generatedTable r.slice && !hidden.get.contains r.number then
      let text := r.slice.str.extract r.slice.startPos ⟨(Rows.endIndented r.slice.str r.after).byte⟩
      let .ok d := Surface.Frame.LiteralTable.read file text r.number | return state
      return (state.1.includeTable (expansion.elim d (locateDeclaration · d)),state.2)
    if Surface.Frame.ColumnTypes.starts r.slice && !hidden.get.contains r.number then
      let .ok types := Surface.Frame.ColumnTypes.read ⟨r.number,words,file,1⟩ | return state
      return (state.1,types)
    let (_,_,kind :: raw :: _) := recordModifiers words | return state
    let name := r.qualify (raw.splitOn "<").head!
    unless needed name && !hidden.get.contains r.number do return state
    if kind == "variant" then return (state.1.includeVariant ⟨r.number,words,file,1⟩ r.qualify,state.2)
    unless kind == "codes" do return state
    let .ok (_,raw) := Headers.codeDeclaration r.slice.str r.toRow.after ⟨r.number,words,file,1⟩ | return state
    let header : Line := ⟨r.number,["codes",name],file,1⟩
    let body := Surface.Frame.ColumnTypes.annotate state.2 raw.body
    let d := {raw with header,body := Surface.Frame.CodeColumns.expandMembers body}
    let d := expansion.elim d (locateDeclaration · d)
    let .ok (updated,_) := Surface.Frame.CodeColumns.declare state.1 d r.owned.names | return state
    return (updated,state.2)
  index.1

def Files.earlyProvider (files : Files) (file : String) (rows : Array Headers.HeaderRow)
    (needed : String → Bool) : FrameInterface :=
  match files.declaredModule? file with
  | some m => (FrameInterface.ofModule m true).toOption.getD {}
  | none => {codes := codeHeaders file rows needed}

structure DeclarationIndex where
  headers : Std.HashMap String FrameInterface := {}
  origins : CodeOrigins := {}
  rows : RowOrigins := {}

def DeclarationIndex.add (index : DeclarationIndex) (file : String) (provider : FrameInterface) :=
  if provider.codes.direct.isEmpty && provider.codes.staticTables.isEmpty then index
  else {headers := index.headers.insert file provider, origins := index.origins.addProvider file provider,
        rows := index.rows.addProvider file provider}

/-- The first phase indexes literal rows. Generated families are shared
    thunks ordered by imports and are forced only by a declaration that
    selects one of them. -/
abbrev Projection := String × Thunk Surface.Frame.Codes

structure Projections where
  groups : Std.TreeMap String Projection := {}
  tables : Std.TreeMap String (List Projection) := {}

inductive Collection where
  | codes (name : String)
  | table (name : String)

def Projections.insert (index : Projections) (key : Collection) (provider : Projection) :=
  match key with
  | .codes n => {index with groups := index.groups.insert n provider}
  | .table n => {index with tables := index.tables.insert n (provider :: index.tables.getD n [])}

def Projections.lookup? (index : Projections) (paths : Thunk Reachable.Paths)
    (name : String) : Option Surface.Frame.CodeGroup := do
  let (file,rows) ← index.groups[name]?
  guard (paths.get.contains file)
  rows.get.group? name

def Projections.lookupRows? (index : Projections) (paths : Thunk Reachable.Paths) (name : String) :=
  visibleRows? (index.tables.getD name []) paths fun sources => sources.get.staticTables[name]?

/-- Keep each lazy scope in the closure so selections reuse it. -/
@[noinline] def DeclarationIndex.lookup? (scope : Thunk Surface.Frame.Codes) (external : Surface.Frame.Codes)
    (earlier : Thunk Projections) (paths : Thunk Reachable.Paths) (name : String) : Option Surface.Frame.CodeGroup :=
  scope.get.group? name <|> external.group? name <|> earlier.get.lookup? paths name

def Files.importCodes (files : Files) (external : Surface.Frame.Codes) (file : String)
    (literal : Thunk DeclarationIndex) (earlier : Thunk Projections) : Surface.Frame.Codes :=
  let paths := Thunk.mk fun _ => (reachableFiles files.dependencies file).erase file
  let scope := literal.map fun providers =>
    (FrameInterface.importProviders {} (files.dependencies.getD file []) providers.headers providers.origins paths).codes
  {indirect := some (DeclarationIndex.lookup? scope external earlier paths)
   inheritedRows? := fun n =>
     let imported := Surface.Frame.NamedRows.merge? (literal.get.rows.lookup? paths n) (earlier.get.lookupRows? paths n)
     Surface.Frame.NamedRows.merge? imported (external.namedRows? n)}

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
    for dep in fileImports src none, path in deps.reverse do
      if dep.public_ then
        edges := edges.alter file (fun paths => some (path :: paths.getD []))
  return edges

def Files.exportedFiles (files : Files) (roots : List String) : Reachable.Paths :=
  if roots.isEmpty then {} else Reachable.visit files.publicEdges {} roots

def Files.publicImports (files : Files) : PublicImports :=
  let edges := files.publicEdges
  if edges.isEmpty then {} else .ofOrder edges {files with dependencies := edges}.importOrder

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

def projectedCodes (file src : String) (families : Surface.Frame.TemplateScope)
    (codes : Surface.Frame.Codes) : Surface.Frame.Codes :=
  match expandFrame file src families codes with
  | .ok (some e) => codeHeaders file (Headers.groups e.source) (fun _ => true) (some e)
  | _ => {}

abbrev ProjectionScopes := Std.HashMap String Projections
abbrev DeclarationScopes := DeclarationIndex × Thunk ProjectionScopes

/-- Every file in a cycle can use literal rows throughout that cycle.
    They all look up projected names in the same preceding index. -/
def Files.projectionIndex (files : Files) (select : String → Surface.Frame.TemplateScope)
    (external : Surface.Frame.Codes)
    (literal : DeclarationIndex) (pending : Std.HashMap String (String × List Collection)) : ProjectionScopes :=
  if pending.isEmpty then {} else
    let seed : ProjectionScopes × Projections := ({},{})
    (files.importOrder.foldl (init:=seed) fun (scopes,earlier) component =>
      component.foldl (init:=(scopes,earlier)) fun (scopes,current) file =>
        let scopes := scopes.insert file earlier
        match pending[file]? with
        | none => (scopes,current)
        | some (src,names) =>
          let groups := Thunk.mk fun _ =>
            let codes := files.importCodes external file (Thunk.pure literal) (Thunk.pure earlier)
            projectedCodes file src (select file) codes
          (scopes,names.foldl (fun all name => all.insert name (file,groups)) current)).1

def Files.declarationIndex (files : Files) (external : Surface.Frame.Codes := {})
    (templates : Surface.Frame.DeclarationFamilies := {})
    (available : FamilyMap := files.availableFamilies.toOption.getD {})
    (published := files.templateProviders templates available) : DeclarationScopes :=
  let seed : DeclarationIndex × Std.HashMap String (String × List Collection) := ({},{})
  let (literal,pending) := files.texts.foldl (init:=seed) fun (index,pending) (file,src) =>
    let rows := Headers.groups src
    let hidden := Thunk.mk fun _ => Comments.hidden src
    let names := rows.toList.filterMap fun row =>
      if !projectedCollection row.slice || hidden.get.contains row.number then none
      else (lineTokens row.slice)[2]?.map fun n => if staticCodes row.slice then Collection.codes (row.qualify n) else Collection.table n
    let pending := if names.isEmpty then pending else pending.insert file (src,names)
    (index.add file (files.earlyProvider file rows (fun _ => true)),pending)
  (literal,Thunk.mk fun _ => files.projectionIndex (files.importedFamilies available · templates published) external literal pending)

/-- Only a name missing from the emitted prefix needs the imported rows. -/
def Files.declarationCodes (files : Files) (external : Surface.Frame.Codes) (file : String)
    (index : Thunk DeclarationScopes := Thunk.mk fun _ => files.declarationIndex external) : Surface.Frame.Codes :=
  files.importCodes external file (index.map Prod.fst) (index.map fun i => i.2.get.getD file {})

abbrev ExpandedTexts := List ((String × String) × Surface.Frame.Codes × Thunk (Except String (Option Surface.Frame.Expansion)))

/-- Share each physical input's expansion between the dimension and header passes. -/
def Files.expansions (files : Files) (available : FamilyMap) (external : Surface.Frame.Codes := {})
    (templates : Surface.Frame.DeclarationFamilies := {})
    (published := files.templateProviders templates available) : ExpandedTexts :=
  let index := Thunk.mk fun _ => files.declarationIndex external templates available published
  files.texts.map fun (file,src) =>
    let imported := files.declarationCodes external file index
    ((file,src), imported, Thunk.mk fun _ => expandFrame (some file) src (files.importedFamilies available file templates published) imported)

abbrev HeaderScopes := String → HeaderBindings

/-- Bind names once, then fill the original visibility index with the resolved
    inputs. Provider identity survives re-export along two public paths. -/
def Files.headerScopes (files : Files) (sources : ExpandedTexts) (types : String → Surface.Frame.TypeNames)
    (templates : Surface.Frame.DeclarationFamilies) (edges : Thunk PublicImports) :
    Except String HeaderScopes := do
  let templates := templates.filter fun _ d => d.inputs?.isSome
  let mut providers := #[]
  let mut available : FamilyMap := {}
  for ((file,src),_,expanded) in sources do
    let e := expanded.get.toOption.join
    let text := (e.map (·.source)).getD src
    unless Rows.any text InputGroups.publicHead do continue
    let locate := fun issue => e.elim issue fun v => v.locateError (some file) issue
    let some p ← (InputGroups.provider? file text (types file) e).mapError locate | continue
    providers := providers.push p
    available := available.insert file p.names
  if providers.isEmpty && templates.isEmpty then return fun file => {types := types file}
  let index := Thunk.mk fun _ => templates.fold (fun idx n row => idx.insert n (row :: idx.getD n [])) (templateIndex available)
  let published := files.templateProviders templates available edges index
  let imports := Std.HashMap.ofList (files.texts.map fun (file,_) =>
    (file,Thunk.mk fun _ =>
      let providers := if (files.dependencies.getD file []).contains file then available.erase file else available
      files.importedFamilies providers file templates published))
  let select := fun path => (imports[path]?).elim (templates : Surface.Frame.TemplateScope) Thunk.get
  let mut plans := #[]
  for p in providers do plans ← (p.plan (select p.path) plans).mapError p.locate
  let results ← InputGroups.resolve plans
  let rows := available.map fun file defs =>
    defs.map fun name row => {row with inputs? := results[(file,name)]?}
  let resolved := fun n (d : Surface.Frame.DeclarationFamily) => (rows.getD d.file {}).getD n d
  let candidates := index.map fun all => all.map fun n defs => defs.map (resolved n)
  let bindings := imports.map fun path initial => initial.map fun scope =>
    let direct := scope.direct.map resolved
    let imports := {scope with direct, published := {scope.published with candidates}}
    ({types := types path, inputs? := some {own := rows.getD path {}, imports}} : HeaderBindings)
  return fun file => match bindings[file]? with
    | some bound => bound.get
    | none => {types := types file, inputs? := some {imports := templates}}

/-- Index only the code families named as dimensions. Ordinary signatures
    can then use the same lexical type bindings as imported constructors. -/
def Files.dimensions (files : Files) (sources : ExpandedTexts)
    (external : Surface.Frame.Codes := {}) : Std.HashMap String Surface.Frame.TypeNames := Id.run do
  let mut providers := #[]
  let mut requests := #[]
  let mut families : Std.HashSet String := {}
  for ((file,src),_,expanded) in sources do
    let dims := Headers.dimensions src fun _ => expanded.get.toOption.join.map (·.source)
    if !dims.groups.isEmpty || (files.declaredModule? file).isSome then providers := providers.push (file,dims.groups,expanded)
    if dims.counts.isEmpty then continue
    for ts in dims.counts do
      families := Surface.Frame.Dimension.families ts families (fun n => dims.owned.names.getD n n)
    requests := requests.push (file,dims)
  if requests.isEmpty then return {}
  let mut index : DeclarationIndex := {}
  for (file,rows,expanded) in providers do
    let mut groups := rows
    if rows.any (fun r => staticCodes r.slice && (lineTokens r.slice)[2]?.any (families.contains ∘ r.qualify)) then
      if let .ok (some e) := expanded.get then groups := Headers.groups e.source
    index := index.add file (files.earlyProvider file groups families.contains)
  let mut result := {}
  for (file,dims) in requests do
    let paths := Thunk.mk fun _ => reachableFiles files.dependencies file
    let env := FrameInterface.importProviders {} (files.dependencies.getD file []) index.headers index.origins paths
    let imported := env.codes.includeDirect (index.headers.getD file {}).codes
    let own := codeHeaders file dims.localCases families.contains
    let lookup := fun n => imported.group? n <|> external.group? n
    let raw := {own with indirect := some lookup}
    let codes := raw.inOwner dims.owned.names
    let names := dims.counts.foldl (Surface.Frame.Dimension.bind codes) {}
    result := result.insert file names
  return result

private def Files.nominalIndex (files : Files) (sources : ExpandedTexts) :
    Std.HashMap String (List String) := Id.run do
  let mut index : Std.HashMap String (List String) := {}
  for ((file,src),_,expanded) in sources do
    let names := if let some m := files.declaredModule? file then
        m.declarations.filterMap Surface.Frame.TypeNames.declared?
      else
        let src := (expanded.get.toOption.join.map Surface.Frame.Expansion.source).getD src
        LocalNames.declared src (Comments.hidden src)
    for n in names do index := index.insert n (file :: index.getD n [])
  return index

private def nominalProvider? (seed : Surface.Frame.Callables)
    (index : Thunk (Std.HashMap String (List String))) (paths : Option (Thunk (Std.HashSet String)))
    (name : String) : Option String :=
  if seed.knowsType name || (index.get.getD name []).any (fun origin =>
      paths.any (fun p => p.get.contains origin)) then some name else none

/-- Build the index once per package and share it across file readers.
    Keep the thunk outside the function that selects the current file. -/
structure NominalScope where
  index : Thunk (Std.HashMap String (List String))
  visible : Std.HashMap String (Thunk (Std.HashSet String))

def Files.nominalScope (files : Files) (sources : ExpandedTexts)
    (scopes : List (String × Thunk (Std.HashSet String))) : NominalScope :=
  ⟨Thunk.mk fun _ => files.nominalIndex sources, .ofList scopes⟩

def Files.headerTypes (files : Files) (scope : NominalScope) (seed : Surface.Frame.Callables)
    (types : String → Surface.Frame.TypeNames) (dimensions : Std.HashMap String Surface.Frame.TypeNames)
    (file : String) : Surface.Frame.TypeNames :=
  let localTypes := (files.names[file]?.map (·.types)).getD {}
  let nominals := (localTypes.insertMany (types file)).insertMany (dimensions.getD file {})
  {nominals with provider? := nominalProvider? seed scope.index scope.visible[file]?}

/-- Share the first header read between name publication and statement
    selection. A repeated source path retains each provisional frame until
    the last applicable declaration enters the cache. -/
inductive HeaderDraft where
  | declared (unit : Module)
  | logical (source : String) (bindings : HeaderBindings) (codes : Surface.Frame.Codes)
      (initial : Thunk (Except String FrameSource))

def Files.headerDrafts (files : Files) (sources : ExpandedTexts) (plans : HeaderScopes) : List (String × HeaderDraft) :=
  sources.map fun ((file,src),codes,expanded) =>
    let draft := match files.declaredModule? file with
      | some m => HeaderDraft.declared m
      | none =>
        let bindings := plans file
        .logical src bindings codes (Thunk.mk fun _ => expandedHeaders src (some file) false bindings expanded.get codes)
    (file,draft)

def HeaderDraft.provider : HeaderDraft → Except String FrameInterface
  | .declared m => FrameInterface.ofModule m true
  | .logical _ _ _ initial => FrameSource.scope <$> initial.get

def statementRule? (src : String) (templates : Surface.Frame.TemplateScope) (local_ : Surface.Frame.DeclarationFamilies)
    (env? : Option FrameInterface) (initial : FrameSource) : Option Surface.Frame.StatementRule := do
  let env ← env?
  let text := (initial.expansion.map (·.source)).getD src
  unless Rows.any text (Surface.Frame.FamilyFragment.Direct.possible (templates.extend local_)) do none
  let env := env.includeProvider initial.localScope
  return env.calls.indexProviders.permitsFragment env.shapes

def finishHeader (file src : String) (templates : Surface.Frame.TemplateScope) (bindings : HeaderBindings)
    (codes : Surface.Frame.Codes) (select : FrameSource → Option Surface.Frame.StatementRule)
    (draft : Except String FrameSource) : Except String FrameSource := do
  let initial ← draft
  let some rule := select initial | return initial
  prepareFrame src (some file) (templates.withRule (some rule)) false bindings codes

def bindStatements (available : FamilyMap) (select : String → Surface.Frame.TemplateScope)
    (imports : Std.HashMap String FrameInterface) (drafts : List (String × HeaderDraft)) :
    Except String (Std.HashMap String FrameSource) := do
  let mut result := {}
  for (file,draft) in drafts do
    let .logical src bindings codes initial := draft | continue
    let templates := select file
    let choose := statementRule? src templates (available.getD file {}) imports[file]?
    let p ← finishHeader file src templates bindings codes choose initial.get
    result := result.insert file p
  return result

/-- A file sees the public declarations in its own import closure.
    A package can additionally supply explicit implementation bindings. -/
def Files.bindFrameImports (files : Files) (focus : Option String := none)
    (seed : Surface.Frame.Callables := {}) (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) (codes : Surface.Frame.Codes := {})
    (templates : Surface.Frame.DeclarationFamilies := {}) (retainReaderTypes := false) :
    Except String Files := do
  let files ← files.bindFileNames
  let includeValues := files.texts.length > 1 || !seed.own.isEmpty
  let callers := files.texts.filterMap fun (file,src) =>
    if includeValues || focus == some file || files.frames.contains file || needsFrameImports src includeValues then some file else none
  if callers.isEmpty then return files
  let available ← files.availableFamilies
  let publicImports := Thunk.mk fun _ => files.publicImports
  let published := files.templateProviders templates available publicImports
  let sources := files.expansions available codes templates published
  let dimensions := files.dimensions sources codes
  let imports := files.dependencies
  let scopes := callers.map fun file => (file, Thunk.mk fun _ => reachableFiles imports file)
  let scope := files.nominalScope sources scopes
  let nominalTypes := files.headerTypes scope seed types dimensions
  let bindings ← files.headerScopes sources nominalTypes templates publicImports
  -- Repeated imports can offer different local names for one declaration.
  let seedCalls := ({} : Surface.Frame.Callables).publish seed
  let members := seed.members.fold (fun m key rows =>
    if key matches .provider _ then m.insert key rows else m) seedCalls.members
  let mut publicCalls := {seedCalls with members}
  let drafts := files.headerDrafts sources bindings
  let mut headers : Std.HashMap String FrameInterface := {}
  let mut codeGroups : CodeOrigins := {}
  let mut shapes : Origins Surface.Frame.RecordShape := {}
  for (file,draft) in drafts do
    let provider ← draft.provider
    let rename := (files.names[file]?).elim (symbol file) fun names => (symbol file) ∘ names.symbol
    publicCalls := publicCalls.publish provider.calls rename
    codeGroups := codeGroups.addProvider file provider
    shapes := provider.shapes.direct.fold (fun index name shape => index.insert name (file,shape)) shapes
    headers := headers.insert file {provider with calls := {}, families := available.getD file {}}
  let peerLayouts : Std.HashMap String Surface.Frame.RecordShapes := headers.fold (fun layouts file provider =>
    provider.shapes.peerLayouts.foldl (fun views (peer,decl) =>
      let target := peerPath file peer
      views.insert target ((views.getD target {}).declare decl)) layouts) {}
  publicCalls := publicCalls.bindAliases
  -- The header pass sees only the defining file. Attach any missing
  -- public alias shapes once the imports are known. Aliases and bodies
  -- in a file share the same lazy reachability walk.
  let pathsByFile := Std.HashMap.ofList scopes
  for declaration in publicCalls.aliases do
    let some file := declaration.file | continue
    let ["type",lhs,_,_] := declaration.words | continue
    let .ok (name,params) := Core.declaredName lhs | continue
    if shapes.contains name then continue
    let some aliases := publicCalls.aliasScope | continue
    let .ok scope := aliases.get | continue
    let .ok target := scope.resolve params lhs | continue
    let some paths := pathsByFile[file]? | continue
    let visible : Surface.Frame.RecordShapes := {indirect := some (shapes.lookup? paths)}
    let expanded := visible.add ["type",lhs,"=",target.spelling]
    if let some shape := expanded.direct[name]? then
      shapes := shapes.insert name (file,shape)
  let names := publicCalls.childNames {}
  for (name,(file,shape)) in shapes do
    if shape.selectors.ordered.any (·.1 == "*") then
      shapes := shapes.insert name (file,shape.resolveSelectors names)
  let selectedNames := shapes.fold (fun keys _ pair => pair.2.indexSelectors keys) {}
  let rowOrigins := headers.fold RowOrigins.addProvider {}
  let mut imported := {}
  for (file,paths) in scopes do
    let deps := files.dependencies.getD file []
    let available := publicCalls.forPeer file files.dependencies
    let calls := {available with
      directImports := (Std.HashSet.ofList deps).insert file,
      fileScope := some ⟨paths,deps,publicImports,!seed.own.isEmpty,seed.typeOrigins⟩}
    let calls := (files.names[file]?).elim calls (·.calls calls)
    let calls := {calls with nominals := calls.nominals.insertMany (dimensions.getD file {})}
    let env := FrameInterface.importProviders calls deps headers codeGroups paths
    let env := {env with shapes := env.shapes.withChildNames names}
    let env := if shapes.isEmpty || deps.isEmpty then env else
      {env with shapes := {env.shapes with indirect := some (shapes.lookup? paths), selectedNames}}
    let env := {env with shapes := (peerLayouts[file]?).elim env.shapes env.shapes.includeDirect}
    let visibleRows := if rowOrigins.isEmpty then env.codes.inheritedRows? else rowOrigins.lookup? paths
    imported := imported.insert file
      {env with published := published file,inputs? := (bindings file).inputs?,codes := {env.codes with inheritedRows? := visibleRows}}
  let select := fun file => files.importedFamilies available file templates published
  let preparedFrames ← bindStatements available select imported drafts
  let readerInputs? : Option ReaderInputs := if retainReaderTypes then
    some ⟨bindings, .ofList (sources.map fun ((file,_),groups,_) => (file,groups))⟩
    else none
  return {files with frameImports := imported, preparedFrames, publicCalls, readerInputs?}

def captureRoots (paths : List System.FilePath) (supplied : Texts) (choices : Implementations)
    (frames : Std.HashMap String Surface.Frame.Pending := {}) : IO Files := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot : Snapshot := {frames}
  let dir ← IO.currentDir
  for path in paths do
    let (resolved, root) ← snapshot.resolve choices (dir / path) none
    snapshot ← Snapshot.visit root resolved overlay choices
  return {snapshot.toFiles with texts := snapshot.texts.reverse}

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {})
    (frames : Std.HashMap String Surface.Frame.Pending := {}) (seed : Surface.Frame.Callables := {})
    (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) : IO Files := do
  let files ← captureRoots paths supplied choices frames
  IO.ofExcept (files.bindFrameImports none seed symbol types)

/-- Module aliases live in the manifest. Leave their rows for the logical
    reader and traverse only file imports in the provisional header graph. -/
private def physicalImports (source : String) (modules : Std.HashSet String) : String × Bool :=
  let deps := fileImports source none
  let skip := Std.HashSet.ofList ((deps.filter (modules.contains ·.name)).toList.map (·.line))
  let raw := if skip.isEmpty then source else
    "\n".intercalate ((source.splitOn "\n").zipIdx.map fun (row,i) => if skip.contains (i+1) then "" else row)
  (raw, deps.any fun dep => !modules.contains dep.name)

/-- A mixed package binds explicit raw declarations before replacing its
    `implements` headers from the shared interface. Imported input groups
    contribute the same typed slots in this pass and in the body reader. -/
def declarationHeaders (sources : Texts) (choices : Implementations)
    (templates : Surface.Frame.DeclarationFamilies := {}) (modules : Std.HashSet String := {}) :
    IO (Std.HashMap String Surface.Frame.Callables) := do
  let mut roots := []
  let mut supplied := []
  for (file,src) in sources.reverse do
    let (text,imports) := physicalImports src modules
    supplied := (file,text)::supplied
    if imports || Rows.any src familyHead then roots := System.FilePath.mk file :: roots
  let files ← if roots.isEmpty then pure ({} : Files) else captureRoots roots supplied choices
  let files ← IO.ofExcept files.bindFileNames
  let families ← IO.ofExcept files.availableFamilies
  let publicImports := Thunk.mk fun _ => files.publicImports
  let published := files.templateProviders templates families publicImports
  let sources' := files.expansions families {} templates published
  let paths := files.texts.map fun (file,_) => (file,Thunk.mk fun _ => reachableFiles files.dependencies file)
  let types := files.headerTypes (files.nominalScope sources' paths) {} (fun _ => {}) (files.dimensions sources' {})
  let bindings ← IO.ofExcept (files.headerScopes sources' types templates publicImports)
  let index := Thunk.mk fun _ => files.declarationIndex {} templates families published
  let mut result := {}
  for (file,src) in sources do
    let imports := files.importedFamilies families file templates published
    let h ← IO.ofExcept (prepareFrame src (some file) imports true {inputs? := (bindings file).inputs?} (codes := files.declarationCodes {} file index))
    result := result.insert file h.scope.calls
  return result


def load (path : System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) :=
  loadRoots [path] supplied choices

/-- Re-admit captured Surface files against their original lexical import maps. No filesystem
    lookup is needed, even if a dependency used a symlink or the sources have since moved. -/
def Files.restore (files : Files) (captures : Array (String × Surface.ModuleCapture)) : Except String Files := do
  let mut result := files
  let mut docs := files.lexicalTexts
  let captured := Std.HashSet.ofList (captures.toList.map Prod.fst)
  for (path,text) in files.texts do
    if !captured.contains path && Surface.Frame.isModule text then
      let (_,frame) ← readFrameModule path text (some path)
      result := {result with frames := result.frames.insert path frame}
    if !captures.isEmpty then docs := docs.insert path text
  for (root,c) in captures do
    let graph ← Surface.ModuleGraph.restore c docs
    result := {result with surfaceCaptures := result.surfaceCaptures.insert root c}
    if graph.frames.isEmpty then
      let m ← lowerGraph graph
      result := {result with surfaceModules := result.surfaceModules.insert root m}
    else
      let (_,m,_) ← frameGraph graph
      result := {result with frames := result.frames.insert root m}
  result.bindFrameImports

/-- Preserve logical package origins when relabeling an already admitted module. -/
def Files.moduleAt (files : Files) (path text : String) (origin : Option (String → String) := none) : Except String Module := do
  let m ← match files.frames[path]? with
    | some frame => lowerFrame frame path (files.frameImports.getD path {})
    | none =>
      if let some linked := files.surfaceModules[path]? then pure linked.unit
      else if let some imports := files.frameImports[path]? then
        parseCore text (some path) imports files.preparedFrames[path]?
      else parse text (some path)
  if origin.isNone then
    if let some env := files.frameImports[path]? then
      let own := (files.preparedFrames[path]?.map (·.scope.calls)).getD {}
      let calls := env.calls.withLocals own
      for d in m.declarations do
        for ln in d.body do
          for target in Targets.ofInstruction ln.content do
            if let some reason := calls.missingImport? target then ln.problem reason
  let m := (files.names[path]?).elim m (·.link m)
  let m := {m with dependencies := files.dependencies[path]?.getD []}
  let some name := origin | return m
  let label := some (name path)
  -- An expanded instruction can belong to a template in another source file.
  let locate := fun (l : Line) => {l with file := if l.file == some path then label else l.file.map name}
  return {m with file := label, declarations := m.declarations.map fun d =>
    {d with header := locate d.header, body := d.body.map locate}}

/-- Schedule translations in source order. The collector can defer a
    diagnostic until its caller has checked that file's package boundary. -/
def Files.mapModules (files : Files) (origin : Option (String → String))
    (collect : String × String → Except String Module → Except String α) : Except String (List α) := do
  let rows ← Surface.orderedMap files.texts.toArray fun src =>
    collect src (files.moduleAt src.1 src.2 origin)
  return rows.toList

def Files.modules (files : Files) : Except String (List Module) :=
  files.mapModules none fun _ result => result

/-- Inspect the caller's lexical interface before lowering its implementation.
    Keep the defining scope even when a declaration originates in a template. -/
def Files.authoringScope (files : Files) (path : String) : Except String FrameInterface := do
  let files ← if files.frameImports.contains path then pure files
    else files.bindFrameImports (some path)
  let imports := files.frameImports.getD path {}
  let declared ← match files.declaredModule? path with
    | some m => FrameInterface.ofModule m
    | none => pure files.preparedFrames[path]!.scope
  return {imports with calls := imports.calls.withLocals declared.calls}

def Files.callScope (files : Files) (path : String) : Except String Surface.Frame.Callables :=
  FrameInterface.calls <$> files.authoringScope path

end Vive.Source
