-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Collections
import Vive.Source.ExpressionResults
import Vive.Source.InputGroups

/-! Build lexical scopes from the captured graph. Bind public input groups
    and headers before selecting statements or translating any body. -/
namespace Vive.Source

abbrev HeaderScopes := String → HeaderBindings

private def templateKey (files : Files) (file name : String) :=
  (files.names.getD file {}).templates.getD name name

/-- Bind names once, then fill the original visibility index with the resolved
    inputs. Provider identity survives re-export along two public paths. -/
def Files.headerScopes (files : Files) (sources : List ExpandedSource) (types : String → Surface.Frame.TypeNames)
    (templates : Surface.Frame.DeclarationFamilies) (issued : Std.HashMap String Issued) (codes : String → Surface.Frame.Codes) :
    Except String HeaderScopes := do
  let archived := files.templateBindings
  let scopes := files.names
  let names : String → Surface.Frame.TypeNames := fun file =>
    ((scopes[file]?.map (·.nominals)) <|> (archived[file]?.map (·.nominals))).getD {}
  let books := fun file => (archived[file]?).elim (codes file) (codes file).inDefinition
  let base : HeaderScopes := fun file =>
    {types := types file,catalogNames := (scopes.getD file {}).toFileExports,
     providers := names,books,issued := issued.getD file {}}
  let roles := Thunk.mk fun _ => Id.run do
    let mut roles : FamilyRoles := {}
    for group in templates :: files.families.values do
      for (_,f) in group do
        if f.statements && !f.roles.isEmpty then
          roles := roles.insert f.definitionId (Thunk.mk fun _ => (base f.file).declaredRoles f.file f.roles)
    return roles
  let base : HeaderScopes := fun file => {(base file) with roles}
  let templates := templates.filter fun _ d => d.signature?.isSome
  let mut providers : Array InputGroups.Provider := #[]
  let mut available : FamilyMap := {}
  for input in sources do
    let file := input.file
    let e := input.expansion?
    let text := e.elim input.source (·.source)
    let defines := !(files.families.getD file {}).isEmpty
    let scope := scopes.getD file {}
    if scope.own.templates.isEmpty then continue
    -- A colliding import would disappear from the signature reader.
    for d in (files.importPlan.scopes.getD file {}).selected do
      if scope.own.templates.contains (Surface.Frame.Logical.publicKey d.local_) then throw (d.conflict d.local_)
    unless (if defines then scope.own else scope.published).templates.keys.any (·.startsWith "..") do continue
    let locate := fun issue => e.elim issue fun v => v.locateError (some file) issue
    let some p ← (InputGroups.provider? file text (base file) e defines).mapError locate | continue
    providers := providers.push p
    available := available.insert file p.names
  if providers.isEmpty && templates.isEmpty then return base
  let select := (files.templateScopes available templates).get
  let key := templateKey files
  let mut plans : Array InputGroups.Plan := #[]
  for p in providers do plans ← (p.plan (select p.path) plans key).mapError p.locate
  let results ← InputGroups.resolve plans
  let rows : FamilyMap := available.map fun file defs =>
    defs.map fun name row => {row with signature? := results[(file,key file name)]?}
  let imports := (files.templateScopes rows templates).get
  return fun file => {base file with inputs? := some ⟨rows.getD file {},imports file⟩}

def Files.headerTypes (files : Files)
    (types : String → Surface.Frame.TypeNames) (dimensions : Std.HashMap String Surface.Frame.TypeNames)
    (file : String) : Surface.Frame.TypeNames :=
  let localTypes := (files.names[file]?.map (·.types)).getD {}
  (localTypes.insertMany (types file)).insertMany (dimensions.getD file {})

/-- The mixed-package declaration pass and the body binder use the
    same lexical inputs. Each lazy index belongs to the whole source set. -/
structure HeaderPlan where
  files : Files
  templates : String → Surface.Frame.TemplateScope
  codes : String → Surface.Frame.Codes
  sources : List ExpandedSource
  dimensions : Std.HashMap String Surface.Frame.TypeNames
  scopes : List (String × ImportPaths)
  bindings : HeaderScopes

def Files.planHeaders (files : Files) (callers : List String)
    (templates : Surface.Frame.DeclarationFamilies) (codes : Surface.Frame.Codes := {})
    (types : String → Surface.Frame.TypeNames := fun _ => {})
    (symbols : FileSymbols := files.symbolsFor) :
    Except String HeaderPlan := do
  let external := if templates.isEmpty then templates else templates.filter fun _ d => d.signature?.isNone
  let families := (files.templateScopes files.families external).get
  let expanded ← files.expandHeaders families codes symbols
  let files := expanded.files
  let sources := expanded.sources
  let edges := files.dependencies
  let scopes := callers.map fun file => (file, importsFor edges file)
  let books := fun file => (files.names.getD file {}).catalog expanded.catalog
  let dimensions := expanded.dimensions books
  let nominalTypes := files.headerTypes types dimensions
  let bindings ← files.headerScopes sources nominalTypes templates expanded.issued books
  return {files,templates := families,codes := books,sources,
          dimensions,scopes,bindings}

def ExpandedSource.headers (input : ExpandedSource) (exportedOnly : Bool) (bindings : HeaderBindings) :=
  expandedHeaders input.source (some input.file) exportedOnly bindings input.expansion input.codes

/-- The defining file publishes a common call index and retains the
    lexical fields and origins needed by each importer. -/
structure HeaderProviders where
  calls : Surface.Frame.Callables
  headers : Std.HashMap String FrameInterface := {}
  preparedFrames : Std.HashMap String FrameSource := {}
  own : ExportIndex := {}
  public_ : ExportIndex := {}
  codes : Surface.Frame.Codes := {}
  tables : Surface.Frame.Tables := {}
  shapes : Surface.Frame.RecordShapes := {}

private def FileExports.withCall (names : FileExports) (n target : String) (c : Surface.Frame.Callable) :=
  let protocols := match c.frame.member with
    | some m => names.protocols.insert m.protocol m.siblings
    | none => names.protocols
  {names with procedures := names.procedures.insert n target,protocols}

def Files.readProviders (files : Files) (seed : Surface.Frame.Callables)
    (symbols : FileSymbols)
    (sources : List ExpandedSource) (plans : HeaderScopes) : Except String HeaderProviders := do
  sources.foldlM (init := {calls := seed}) fun out input => do
    let file := input.file
    let names := plans file
    let frame ← input.headers false names
    let provider := frame.scope
    let preparedFrames := out.preparedFrames.insert file frame
    let ns := files.names.getD file {}
    let key := (symbols.get file).get
    let mut own := ns.own
    let mut public_ := ns.published
    for (n,c) in provider.calls.own do
      let private_ := c.origin.words.head? == some "private"
      let target := if private_ && !files.interfaces.contains file then n else key n
      own := own.withCall n target c
      unless private_ do public_ := public_.withCall n target c
    let numeric := FileExports.overlay provider.tables frame.privateTables
    -- Table headers keep the authored name and field suffix until this pass.
    let tables := if own.tables.isEmpty then FileExports.overlay out.tables numeric else
      numeric.fold (init := out.tables) fun ts n kind =>
        ts.insert ((ns.tableTarget? n).getD n) (kind.mapOffsets fun k => own.tables.getD k k)
    let calls := out.calls.publish provider.calls (fun n => own.procedures.getD n n)
    return {calls,tables,headers := out.headers.insert file provider,preparedFrames,
            own := out.own.insert file own,public_ := out.public_.insert file public_,
            codes := (out.codes.includeDirect provider.codes).includeDirect frame.privateCases,
            shapes := out.shapes.includeDirect provider.shapes}

/-- An explicit procedure parameter can be supplied by another root.
    Count identities, so re-exporting the same worker cannot create ambiguity. -/
def HeaderProviders.compose (p : HeaderProviders) (files : Files) : Except String Files := do
  let mut names := files.names
  for (file,env) in p.headers do
    let api := names.getD file {}
    api.checkConstructors p.calls file "" api.nominals env.calls.own
    if env.calls.bindings.isEmpty then continue
    let mut scope := api
    for (n,line) in env.calls.bindings do
      let problem := fun (reason : String) => s!"{importSite (line.file.getD file) line.number}: 'import proc {n}' {reason}"
      let collect := fun (keys : Std.HashSet String) _ (exports : FileExports) =>
        exports.procedures[n]?.elim keys keys.insert
      let keys := files.exports.fold collect (files.moduleExports.fold collect {})
      match keys.toList with
      | [target] =>
        -- A private worker and a public entry can have the same unqualified key.
        let private_ := scope.own.procedures.contains n && !scope.published.procedures.contains n
        if private_ || scope.procedures[n]?.any (· != target) ||
            scope.nominals[n]?.any (fun k => (p.calls.byteDeclaration? k).isNone) then
          throw (problem "conflicts with an existing declaration. Rename the declaration or selection.")
        scope := {scope with procedures := scope.procedures.insert n target}
      | [] => throw (problem "has no public provider")
      | _ => throw (problem "has multiple providers")
    names := names.insert file scope
  return {files with names}

/-- An imported template and an open descriptor can issue calls in
    their defining file. Keep those workers out of ordinary name lookup. -/
def HeaderProviders.bindCalls (p : HeaderProviders) (files : Files) (seed : Surface.Frame.Callables) :
    Surface.Frame.Callables := Id.run do
  let calls := p.calls
  let mut associated := calls.associated
  let mut defs := files.templateBindings
  let mut privateCalls := seed.privateCalls
  let mut privateOrigins := seed.tables.privateOrigins
  let mut implementations := #[]
  for (file,env) in p.headers do
    let templates := !(files.families.getD file {}).isEmpty
    let entries := env.calls.implementations
    if !templates && entries.isEmpty then continue
    let mut ns := files.names.getD file {}
    if templates || entries.any (fun i => i.types.bound && ns.privateInterface i.protocol) then
      let mut own := ns.own
      for (n,c) in env.calls.own do
        if c.origin.words.head? != some "private" || (!templates && c.frame.member.isNone) then continue
        let id := ns.declarationSymbol n ++ "@" ++ file
        privateCalls := privateCalls.insert id c
        own := {own with procedures := own.procedures.insert n id}
      ns := {ns with own,procedures := ns.procedures.insertMany own.procedures}
    if templates then
      let frame := p.preparedFrames.getD file {}
      for (n,_) in frame.privateTables do
        privateOrigins := privateOrigins.insert ((ns.tableTarget? n).getD n) file
      -- Numeric columns emit private workers under their schema names.
      for (_,group) in frame.privateCases.direct do
        if group.attributes.isNone then continue
        let .ok fields := group.columns.get.val | continue
        for c in fields do
          if c.width.isSome then privateOrigins := privateOrigins.insert c.name file
      defs := defs.insert file (ns.definition env.calls.methods)
    if !entries.isEmpty then implementations := implementations.push (ns,env.calls)
  -- A generated implementation can use another file's private interface.
  -- Finish all template scopes before indexing the receiver bindings.
  let calls := {calls with privateCalls,definitions := defs}
  for (ns,provider) in implementations do
    let local_ := {calls with own := provider.own,protocols := provider.protocols}
    associated := local_.indexImplementations (ns.interface? calls) provider.implementations associated (Targets.bound ∘ ns.symbol)
  let workers := p.tables.insertMany seed.tables.workers
  return {calls with associated,tables := {workers,privateOrigins}}

/-- Project each file's lexical calls and rows onto shared declaration indexes. -/
def HeaderProviders.imports (providers : HeaderProviders) (files : Files) (plan : HeaderPlan)
    (seed : Surface.Frame.Callables) (symbols : FileSymbols) (packed : Surface.Frame.RecordShapes := {}) :
    Std.HashMap String FrameInterface :=
  let headers := providers.headers
  let peerLayouts : Std.HashMap String Surface.Frame.RecordShapes := headers.fold (fun layouts file provider =>
    provider.shapes.peerLayouts.foldl (fun views (peer,decl) =>
      let target := peerPath file peer
      views.insert target ((views.getD target {}).declare decl)) layouts) {}
  let frames := headers.fold (fun all _ provider => all.insertMany provider.calls.frames) ({} : Std.HashMap String FrameSyntax.Frame)
  let frames := FileExports.overlay frames seed.frames
  let shapes := providers.calls.layouts providers.shapes
  let layouts := {packed with indirect := some (fun id => shapes.direct[id]?),
                              selectedNames := shapes.selectedNames.insertMany packed.selectedNames}
  let catalog := Thunk.pure providers.codes
  plan.scopes.foldl (init := {}) fun imported (file,paths) =>
    let ns := files.names.getD file {}
    let scope : Surface.Frame.FileScope :=
      {ns.toFileExports with paths,symbolPrefix := (symbols.get file).get "",packageTypes := seed.typeOrigins}
    let calls := ns.calls (providers.calls.forFile file scope)
    let bindings := plan.bindings file
    let instances := generatedBindings bindings.issued ns.own (calls.definitions[·]?)
    let calls := {calls with instances,frames,nominals := calls.nominals.insertMany (plan.dimensions.getD file {})}
    let layouts := (peerLayouts[file]?).elim layouts layouts.includeDirect
    let codes := {ns.catalog catalog with issued := .pure bindings.issued}
    imported.insert file {calls,shapes := layouts,templates := plan.templates file,
                          inputs? := bindings.inputs?,codes}

/-- Publish declarations and prepare the bodies using the resolved
    file scopes. Packages can supply their own module members first. -/
def Files.bindHeaders (files : Files) (focus : Option String)
    (seed : Surface.Frame.Callables) (symbols : FileSymbols)
    (types : String → Surface.Frame.TypeNames) (codes : Surface.Frame.Codes)
    (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool)
    (packed : Surface.Frame.RecordShapes := {}) : Except String Files := do
  let includeAll := !files.owners.isEmpty || files.texts.length > 1 || !seed.own.isEmpty
  let callers := files.texts.filterMap fun (file,src) =>
    if includeAll || focus == some file || needsFrameImports src then some file else none
  if callers.isEmpty then return files
  let plan ← files.planHeaders callers templates codes types symbols
  let files := plan.files
  -- Repeated imports can offer different local names for one declaration.
  let seedCalls := ({} : Surface.Frame.Callables).publish seed
  let providers ← files.readProviders seedCalls symbols plan.sources plan.bindings
  let bound := {providers with calls := providers.calls.bindAliases}
  let files ← files.bindExports providers.own providers.public_ (some bound.calls)
  let files ← providers.compose files
  let providers := {bound with calls := bound.bindCalls files seed,codes := codes.includeDirect bound.codes}
  let imported := providers.imports files plan seed symbols packed
  let pending := providers.preparedFrames.fold (fun batch file p =>
    if p.inferred.isEmpty then batch else (file,p) :: batch) []
  let (resolved,templates) ← resolveExpressions (imported.getD · {}) pending
  let prepared := resolved.foldl (fun frames (file,types) =>
    frames.modify file (·.typed types)) providers.preparedFrames
  let imported := templates.elim imported fun privateCalls =>
    imported.map fun _ scope => {scope with calls.privateCalls := privateCalls}
  let readerInputs? : Option ReaderInputs := if retainReaderTypes then
    some ⟨plan.bindings, .ofList (plan.sources.map fun input => (input.file,input.codes)), providers.shapes⟩
    else none
  return {files with frameImports := imported, preparedFrames := prepared, publicCalls := providers.calls, readerInputs?}

/-- A file sees the public declarations in its own import closure.
    A package can additionally supply explicit implementation bindings. -/
def Files.bindFrameImports (files : Files) (focus : Option String := none)
    (seed : Surface.Frame.Callables := {}) (symbol : FileSymbols := FileSymbols.plain)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) (codes : Surface.Frame.Codes := {})
    (templates : Surface.Frame.DeclarationFamilies := {}) (retainReaderTypes := false)
    (packed : Surface.Frame.RecordShapes := {}) : Except String Files := do
  let symbols := files.symbolsFor symbol
  let files ← files.bindFileNames symbols
  files.bindHeaders focus seed symbols types codes templates retainReaderTypes packed

/-- Inspect the caller's lexical interface before lowering its implementation.
    Keep the defining scope even when a declaration originates in a template. -/
def Files.authoringScope (files : Files) (path : String) : Except String FrameInterface := do
  let files ← if files.frameImports.contains path then pure files
    else files.bindFrameImports (some path)
  let imports := files.frameImports.getD path {}
  let declared := files.preparedFrames[path]!.scope
  return {imports with calls := imports.calls.withLocals declared.calls,
                       templates := imports.templates.extend (files.families.getD path {})}

def Files.callScope (files : Files) (path : String) : Except String Surface.Frame.Callables :=
  FrameInterface.calls <$> files.authoringScope path

end Vive.Source
