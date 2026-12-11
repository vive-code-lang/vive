-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Refinements
import Vive.Core.Declarations.Checked
import Vive.Core.DeferredIndex
import Vive.Surface.Package.Sources

namespace Vive.Compiler.Package
open Lean Core
open Surface.Package (Templates)

/-- The body determines which instruction rows are literal. -/
private instance : ToJson (Source.AssemblyText.Literals body) := ⟨fun _ => .null⟩
private instance : FromJson (Source.AssemblyText.Literals body) := ⟨fun _ => .ok ⟨_,rfl⟩⟩

private instance : ToJson Surface.Frame.TemplateFormal where
  toJson f := match f.input with
    | .text => .str f.key
    | .capture ty => .str (f.key ++ ":" ++ ty.elim "expr" Subtype.val)
    | .fallback src => Json.mkObj [("key", .str f.key), ("default", .str src)]

private instance : FromJson Surface.Frame.TemplateFormal where
  fromJson? json := do
    if json matches .obj .. then
      return ⟨← json.getObjValAs? String "key", .fallback (← json.getObjValAs? String "default")⟩
    match (← json.getStr?).splitOn ":" with
    | [key] => return ⟨key,.text⟩
    | [key,ty] =>
      let some input := Surface.Frame.TemplateInput.annotated? ty | throw "invalid fragment input type"
      return ⟨key,input⟩
    | _ => throw "invalid template parameter"

/-- The original string form stands for a braced local. -/
private instance : ToJson Surface.Frame.FragmentLocal where
  toJson key :=
    if String.front key == '{' then .str (Surface.Frame.Family.unbraced key)
    else Json.mkObj [("bare",.str key)]

private instance : FromJson Surface.Frame.FragmentLocal where
  fromJson?
    | .str key => .ok ("{" ++ key ++ "}")
    | j => j.getObjValAs? String "bare"

private instance : ToJson (Std.HashSet String) where
  toJson s := toJson s.toList
private instance : FromJson (Std.HashSet String) where
  fromJson? j := Std.HashSet.ofList <$> fromJson? j
deriving instance ToJson, FromJson for Surface.Site, Surface.ColumnName, Surface.TokenRole, Surface.Token
deriving instance ToJson, FromJson for Surface.Expr, Surface.Stmt
deriving instance ToJson, FromJson for Surface.Frame.PlaceNames, Surface.Frame.PlaceBinding
deriving instance ToJson, FromJson for Surface.Frame.Logical.Parameter

private instance : ToJson Surface.Frame.PublishedInputs where
  toJson ps := toJson ps.val

private instance : FromJson Surface.Frame.PublishedInputs where
  fromJson? j := do Surface.Frame.PublishedInputs.check (← fromJson? j)

deriving instance ToJson, FromJson for Surface.Frame.DeclarationFamily

structure SourceRequest where
  identity : String
  directory : String
  sources : List String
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
  let rows := Std.HashMap.ofList ((units.flatMap (·.members)).map fun m => (m.signature.name,m.requirements))
  return Declarations.ofChecked checked rows

/-- Feed dependency declarations into the same signature scope as source files.
    Final package visibility includes the shared module interface's restrictions. -/
def dependencyCalls (deps : List Unit) : Result Surface.Frame.Callables := do
  let mut calls := {}
  for dep in deps do
    let publicNames := Std.HashSet.ofList (dep.members.filterMap fun m =>
      if m.signature.isPrivate then none else some m.signature.name)
    for file in dep.headers do
      for d in file.declarations do
        calls := calls.withType d
        let some p := d.procedure | continue
        let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
        if d.isPrivate then calls := calls.hide name d.header
        else if publicNames.contains name then calls := calls.insert name c
  for dep in deps do
    for (name,row) in dep.methods do
      let some c := calls.find? name | continue
      if c.frame.member.isNone then continue
      for (name,family) in row.families do
        let key := c.memberKey name
        let types := family.associated.map Core.Ty.spelling
        calls := {calls with associated := calls.associated.insert key (.ordered types family.params)}
      for (types,_) in row.targets do
        let key := c.memberKey types.head!.spelling
        calls := {calls with associated := calls.associated.insert key (.ordered (types.tail!.map Core.Ty.spelling))}
  return calls

private structure PhysicalSources where
  files : Source.Files
  modules : List Source.Module
  paths : List String
  localFiles : Bool
  direct : Std.HashMap String Surface.Package.FramedText
  lexical : Std.HashMap String Source.FrameInterface
  templates : Templates

private def loadPhysical (r : SourceRequest) (deps : List Unit) (overlay : Option (Std.HashMap String String))
    (root : System.FilePath) (choices : Source.Implementations) (dependencies : Surface.Frame.Callables)
    (prepared : Surface.Package.Prepared) (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool) : IO PhysicalSources := do
  let dir := root.toString ++ "/"
  let mut modules := #[]
  let mut paths := prepared.paths ++ (r.providers.flatMap (fun (a,b) => [dir++a,dir++b])).toArray
  let mut logical : Std.HashMap String (Surface.Package.SourceInfo × Surface.Package.Names) := {}
  for info in prepared.infos do
    let ctx ← IO.ofExcept (info.names prepared.scope)
    let ctx := {ctx with privateNames := prepared.privateNames.getD info.disk {}}
    logical := logical.insert (← Surface.ModuleGraph.overlayPath (root / info.disk)).toString (info,ctx)
  let home := r.identity ++ "/"
  let origin := fun (path : String) =>
    if path.startsWith dir then home ++ path.drop dir.length else path
  let mut supplied := (overlay.getD {}).toList
  for (disk,text) in prepared.coreText do
    supplied := ((← Surface.ModuleGraph.overlayPath (root / disk)).toString,text) :: supplied
  let roots := r.sources ++ prepared.coreText.toList.map Prod.fst
  let symbol := fun (path name : String) => (logical[path]?).elim name fun (_,ctx) => ctx.local name
  let mut shapes : Surface.Frame.RecordShapes := {}
  let mut codes : Surface.Frame.Codes := {}
  let mut tables : Surface.Frame.Tables := {}
  for dep in deps do
    for file in dep.headers do
      -- A bundled dependency can contain modules beyond its manifest roots.
      if file.file.any (·.startsWith home) then
        throw (IO.userError s!"a dependency already contains package '{r.identity}'")
      for d in file.declarations do
        shapes ← IO.ofExcept (Source.Headers.importShape shapes d)
        codes ← IO.ofExcept (Surface.Frame.CodeColumns.addHeader codes d)
        if let ["table",name,_] := d.words then
          unless tables.contains name do tables := Source.Headers.addTable tables d.words
        for (column,kind) in ← IO.ofExcept (Surface.Frame.CodeColumns.tables d) do
          tables := tables.insert column kind
  let imported := shapes
  let captured ← Source.captureRoots (roots.map fun s => root / System.FilePath.mk s) supplied choices prepared.frames
  let files ← IO.ofExcept (captured.bindFrameImports none dependencies symbol
    (fun path => (logical[path]?).elim {} (·.2.typeNames)) codes templates retainReaderTypes)
  for (_,p) in prepared.frames do
    for d in p.unit.declarations do shapes ← IO.ofExcept (Source.Headers.importShape shapes d)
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
  for (path,_,ctx) in logical do
    if let some env := frameImports[path]? then
      let calls := directory.frameScope ctx env.calls
      if let some frame := files.frames[path]? then
        let own ← IO.ofExcept (Source.FrameInterface.ofModule frame.unit)
        associated ← IO.ofExcept (Surface.Frame.Interface.index (calls.withLocals own.calls) own.calls.associated associated)
      frameImports := frameImports.insert path {env with calls,shapes := visibleShapes shapes env.shapes}
  if !associated.isEmpty then
    frameImports := frameImports.map fun _ env => {env with calls := {env.calls with associated}}
  let files := {files with frameImports}
  paths := paths ++ files.sourcePaths
  let mut direct := prepared.direct
  let mut lexical := prepared.lexical
  let mut compiled := prepared.compiled
  let mut published : Templates := []
  let mut wanted := files.exportedFiles ((r.templates.getD []).map (dir ++ ·))
  let locate := fun path (d : Source.Declaration) =>
    let site := fun (l : Source.Line) => {l with file := path}
    {d with header := site d.header,body := d.body.map site}
  let rows ← IO.ofExcept (files.mapModules (some origin) fun src result => pure (src,result))
  for ((path,src),result) in rows do
    unless path.startsWith dir do
      let std := ((← Surface.ModuleGraph.libraries).core / "std").toString ++ "/"
      if path.startsWith std && path.endsWith ".vive" then
        let name := (path.drop std.length).dropRight ".vive".length
        throw (IO.userError s!"{path}: source lies outside package '{r.identity}'. Remove the file import and select \"{name}\" in std.modules under [dependencies] in vive.toml.")
      throw (IO.userError s!"{path}: source lies outside package '{r.identity}'; declare the dependency in vive.toml")
    if !wanted.isEmpty && wanted.contains path then
      let definitions ← IO.ofExcept (Surface.Frame.declarationFamilies path src)
      let groups := (files.frameImports.getD path {}).ownInputs.map fun _ d =>
        {d with sourceSite? := d.sourceSite?.map fun (file,col) => (origin file,col)}
      let definitions := definitions.union groups
      let definitions := Surface.Frame.Collection.captureModes (origin path) definitions (files.frameImports.getD path {}).templates
      published := definitions.toList ++ published
      wanted := wanted.erase path
    let m ← IO.ofExcept result
    let m := {m with dependencies := (files.dependencies.getD path []).map origin}
    if let some (_,ctx) := logical[path]? then
      let m ← IO.ofExcept (Surface.Package.linkCore ctx m)
      let values := compiled[ctx.file]?.map (·.declarations) |>.getD #[]
      compiled := compiled.erase ctx.file
      let m := {m with declarations := m.declarations ++ values.map (locate m.file)}
      modules := modules.push m
    else modules := modules.push m
    if overlay.isSome then
      -- Replay uses the same source scope that chose fresh worker names.
      -- The compiled headers also contain those generated workers.
      let imports := files.frameImports.getD path {}
      if let some frame := files.frames[path]? then
        let own ← IO.ofExcept (Source.FrameInterface.ofModule frame.unit)
        lexical := lexical.insert (origin path) (imports.includeProvider own)
      else
        let raw := files.preparedFrames.getD path {}
        if !raw.headers.isEmpty || Source.hasEmbedded src then
          lexical := lexical.insert (origin path) (imports.includeProvider raw.localScope)
          let capture := Surface.Package.FramedText.ofFile src raw (files.names.getD path {})
            imports.tables ((logical[path]?).map Prod.snd)
          let bodyInputs? := if raw.expansion.isNone && capture.owner?.isNone then some (imports,raw) else none
          direct := direct.insert (origin path) {capture with bodyInputs?}
  for info in prepared.infos do
    if let some m := compiled[info.disk]? then
      let path := some (r.identity ++ "/" ++ info.disk)
      let m := {m with file := path, declarations := m.declarations.map (locate path)}
      modules := modules.push m
  let mut seen : Std.HashSet String := {}
  let mut distinct := #[]
  for p in paths do
    unless seen.contains p do
      seen := seen.insert p
      distinct := distinct.push p
  unless wanted.isEmpty do
    throw (IO.userError s!"template file '{wanted.toList.head!.drop dir.length}' is not a source of '{r.identity}'")
  let relativeSource := fun (path : String) => path.endsWith ".vive" && !(System.FilePath.mk path).isAbsolute
  let localFiles := overlay.isNone && r.contract.isNone && r.providers.isEmpty &&
    (r.logicalModules.getD []).isEmpty && r.sources.all relativeSource &&
    files.localImports && files.aliases.isEmpty && files.surfaceModules.isEmpty && files.frames.isEmpty
  return ⟨files,modules.toList,distinct.toList,localFiles,direct,lexical,← IO.ofExcept (unionBy published Prod.fst)⟩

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

/-- Apply the same key and collision rules to imported and queried templates. -/
def readTemplates (items : Templates) : Result Templates := do
  let unique ← unionBy items Prod.fst
  for (key,f) in unique do
    unless (Source.templateName? key f).isSome do
      throw s!"invalid package template key '{key}'"
  return unique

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
  let localAliases := files.files.preparedFrames.fold (init := #[]) fun out _ f =>
    out ++ f.localNames.aliases
  let prepared := {prepared with
    localAliases, direct := files.direct, lexical := files.lexical, templates := files.templates}
  return ⟨files.files,files.modules,files.paths,files.localFiles,prepared,overlay.isSome⟩

structure ExpansionQueries where
  calls : Std.HashSet String := {}
  types : Std.HashSet String := {}
  templates : Std.HashSet String := {}

/-- A package template precedes a public file re-export. A visible
    procedure or constructor precedes an implicit fragment call.
    Expansion removes those choices from the checked declarations. -/
private def expansionQueries (r : SourceRequest) (files : Source.Files) : ExpansionQueries := Id.run do
  if r.imports.isEmpty then return {}
  let mut scopes : List (String × Source.LocalNames.Scope) := []
  for (file,f) in files.preparedFrames do
    if f.expansion.isSome && !f.headers.isEmpty then scopes := (file,f.localNames) :: scopes
  let some env := files.texts.findSome? (fun (file,_) => files.frameImports[file]?) | return {}
  let edges := (env.calls.fileScope.map (·.publicImports.get.edges)).getD {}
  if scopes.isEmpty && edges.isEmpty then return {}
  let exposed := edges.fold (init := ({} : Std.HashSet String)) fun paths _ deps => paths.insertMany deps
  let mut templates : Std.HashSet String := {}
  for file in exposed do
    templates := templates.insertMany (files.frameImports.getD file {}).ownInputs.keys
  let mut providers : Std.HashMap String (List String) := {}
  for (name,group) in env.published.candidates.get do
    for f in group do
      if exposed.contains f.file then templates := templates.insert name
      if !scopes.isEmpty && f.statements && !f.assembly then
        providers := providers.insert f.file (name :: providers.getD f.file [])
  let mut imported := []
  for (name,f) in r.templateImports.getD [] do
    templates := templates.erase name
    if f.statements && !f.assembly then imported := name :: imported
  if scopes.isEmpty || (providers.isEmpty && imported.isEmpty) then return {templates}
  -- Pool roots by open prefix, traversing each import diamond only once.
  let select := fun (prefixes : Source.LocalNames.Scope → List String) => Id.run do
    let mut roots : Std.HashMap String (List String) := {}
    for (file,s) in scopes do
      for stem in prefixes s do
        roots := roots.insert stem (file :: files.dependencies.getD file [] ++ roots.getD stem [])
    let mut names : Std.HashSet String := {}
    for (stem,paths) in roots do
      for name in imported do names := names.insert (stem ++ name)
      for file in Source.Reachable.visit edges {} paths do
        for name in providers.getD file [] do names := names.insert (stem ++ name)
    return names
  let exact := select fun _ => [""]
  return {calls := exact.union (select (·.targets.prefixes)), types := exact.union (select (·.types.prefixes)), templates}

structure Admitted where
  product : Product
  modules : List Source.Module
  paths : List String
  sources : Surface.Package.Prepared
  /-- Only a retained source unit needs its exact slice import environment. -/
  sliceImports? : Option (String × List Unit) := none
  localFiles : Bool := false
  expanded : ExpansionQueries := {}

/-- A Core implementation may rename the slots of a typed interface.
    Resolve edit positions after expanding logical parameters into carriers. -/
def editPositions (p : Surface.Package.Prepared) : Std.HashMap String (List Nat) :=
  p.signatures.fold (init := {}) fun edits name call =>
    let positions := call.frame.formals.zipIdx.filterMap fun (f,i) =>
      if call.mode f == .edit then some i else none
    if positions.isEmpty then edits else edits.insert name positions

/-- Discover calls from computed tables after expansion and name resolution.
    The usual checker handles unresolved calls and indirect selections. -/
private def tableImports (program : Program) (dep : Unit) : Result (List String) := do
  if !program.procs.any (·.tabulate.isSome) && !dep.members.any (·.signature.tabulate.isSome) then return []
  let own ← ProcedureScope.bind program.procs true
  let scope ← own.addImports (dep.members.map (·.signature))
  let local_ := Std.HashMap.ofList (own.procs.map fun d => (d.name,d))
  let external := Std.HashMap.ofList (dep.members.map fun m => (m.signature.name,m))
  let tables := scope.procs.filter (·.tabulate.isSome)
  let reached ← Analysis.Reachable.reachableFromRoots (tables.map (·.name)) fun n => do
    if let some m := external[n]? then return m.calls
    let some d := local_[n]? | return []
    return d.body.toList.filterMap fun line => do
      let call ← line.content.call?.toOption.join
      let callee ← (scope.resolveCall d.layoutSite (Source.Targets.name call.target)).toOption
      return callee.name
  return reached.filter fun name => (external[name]?).any (·.body.isNone)

abbrev OpenTables := List String → IO (List Member)

/-- Spawn permissions depend on the published ABI. Only hand-written Core
    needs to reconstruct SSA to prove its entry and return ranges. -/
private def checkModuleContracts (image : Unit) (deps : List Unit)
    (surface : Std.HashSet String) (contracts : Refinement.Contracts) : Result _root_.Unit := do
  let sigs := deferredIndex fun _ =>
    SSA.signatures ((image.members ++ deps.flatMap (·.members)).map (·.signature))
  for m in image.members do
    let some body := m.body | continue
    let d := body.decl
    if m.abi.parallel then
      if let some c := contracts[d.name]? then
        unless c.spawn do throw s!"{d.location}: {c.site} requires a spawn effect"
    unless surface.contains d.name do
      checkRefinements (body.open sigs.get) contracts

/-- The package builder and editor admit the same units and check the same
    refinements. Only an editor supplies an overlay and retains located syntax. -/
def LoadedSources.admit (loaded : LoadedSources) (r : SourceRequest) (deps : List Unit)
    (old : List (String × Previous)) (openTables? : Option OpenTables := none) (summaries := true) : IO Admitted := do
  let ⟨files,modules,paths,localFiles,prepared,editor⟩ := loaded
  let expanded := if editor then {} else expansionQueries r files
  let infos := prepared.infos.toList
  let rules := prepared.rules
  let origins := Std.HashMap.ofList (infos.flatMap fun input =>
    input.functions.map fun name => (name, r.identity ++ "/" ++ input.origin))
  let hidden := Std.HashSet.ofList (infos.flatMap (·.privateMembers))
  let contracts := Std.HashMap.ofList (rules.map fun c => (c.name,c))
  let surface := Std.HashSet.ofList (infos.flatMap fun o => if o.authoredSurface then o.functions else [])
  let refine := refineMember surface contracts
  let check := fun dep source headers => admitDeclared r.identity ⟨old,r.memoRecords⟩ origins hidden refine
    (editPositions prepared) (r.dataSymbols.getD []) dep source headers summaries
  let result ← match openTables? with
    | none => IO.ofExcept (withDeclarations modules deps check)
    | some supply => do
      let (dep,source,headers) ← IO.ofExcept (withDeclarations modules deps fun d s h => pure (d,s,h))
      let wanted := (tableImports source.program dep).toOption.getD []
      let dep ← if wanted.isEmpty then pure dep else do
        let more ← supply wanted
        IO.ofExcept (coalesce (deps ++ [⟨[],[],more,[],[],[]⟩]))
      IO.ofExcept (check dep source headers)
  unless rules.isEmpty do
    IO.ofExcept (checkModuleContracts result.image deps surface contracts)
  if let some contract := r.contract then
    let path := System.FilePath.mk r.directory / contract
    let expected ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    IO.ofExcept ((Promises.check result.image prepared.logical expected).mapError fun err => s!"{path}: {err}")
  let children := editor && result.image.members.any (fun m => !m.signature.childWindows.isEmpty)
  return ⟨result,modules,paths,prepared,if children then some (r.identity,deps) else none,localFiles,expanded⟩

def admitSources (r : SourceRequest) (deps : List Unit) (old : List (String × Previous))
    (overlay : Option (Std.HashMap String String) := none) (openTables? : Option OpenTables := none) : IO Admitted := do
  (← loadSources r deps overlay).admit r deps old openTables?

end Vive.Compiler.Package
