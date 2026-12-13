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
    (templates : Surface.Frame.DeclarationFamilies) :
    Except String HeaderScopes := do
  let templates := templates.filter fun _ d => d.inputs?.isSome
  let archived := files.templateBindings
  let scopes := files.names
  let names : String → Surface.Frame.TypeNames := fun file =>
    ((scopes[file]?.map (·.nominals)) <|> (archived[file]?.map (·.nominals))).getD {}
  let mut providers : Array InputGroups.Provider := #[]
  let mut available : FamilyMap := {}
  for input in sources do
    let file := input.file
    let e := input.expansion?
    let text := e.elim input.source (·.source)
    unless Rows.any text InputGroups.publicHead do continue
    let locate := fun issue => e.elim issue fun v => v.locateError (some file) issue
    let some p ← (InputGroups.provider? file text {types := types file,providers := names} e).mapError locate | continue
    providers := providers.push p
    available := available.insert file p.names
  if providers.isEmpty && templates.isEmpty then return fun file => {types := types file, providers := names}
  let select := files.templateScopes available templates
  let key := templateKey files
  let mut plans : Array InputGroups.Plan := #[]
  for p in providers do plans ← (p.plan (select p.path) plans (key p.path)).mapError p.locate
  let results ← InputGroups.resolve plans
  let rows : FamilyMap := available.map fun file defs =>
    defs.map fun name row => {row with inputs? := results[(file,key file name)]?}
  let imports := files.templateScopes rows templates
  return fun file => {types := types file, providers := names, inputs? := some ⟨rows.getD file {},imports file⟩}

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
    (symbol : String → String → String := fun _ n => n) :
    Except String HeaderPlan := do
  let external := if templates.isEmpty then templates else templates.filter fun _ d => d.inputs?.isNone
  let families := files.templateScopes files.families external
  let expanded ← files.expandHeaders families codes symbol
  let files := expanded.files
  let sources := expanded.sources
  let edges := files.dependencies
  let scopes := callers.map fun file => (file, importsFor edges file)
  let dimensions := expanded.dimensions
  let nominalTypes := files.headerTypes types dimensions
  let bindings ← files.headerScopes sources nominalTypes templates
  return {files,templates := families,codes := expanded.codes,sources,
          dimensions,scopes,bindings}

def ExpandedSource.headers (input : ExpandedSource) (exportedOnly : Bool) (bindings : HeaderBindings) :=
  expandedHeaders input.source (some input.file) exportedOnly bindings input.expansion.get input.codes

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
  shapes : Std.HashMap String Surface.Frame.RecordShape := {}

private def FileExports.withCall (names : FileExports) (n target : String) (c : Surface.Frame.Callable) :=
  let protocols := match c.frame.member with
    | some m => names.protocols.insert m.protocol m.siblings
    | none => names.protocols
  {names with procedures := names.procedures.insert n target,protocols}

def Files.readProviders (files : Files) (seed : Surface.Frame.Callables)
    (symbol : String → String → String)
    (sources : List ExpandedSource) (plans : HeaderScopes) : Except String HeaderProviders := do
  sources.foldlM (init := {calls := seed}) fun out input => do
    let file := input.file
    let names := plans file
    let frame ← input.headers false names
    let provider := frame.scope
    let preparedFrames := out.preparedFrames.insert file frame
    let ns := files.names.getD file {}
    let key := files.symbolFor symbol file
    let mut own := ns.own
    let mut public_ := ns.published
    for (n,c) in provider.calls.own do
      let private_ := c.origin.words.head? == some "private"
      let target := if private_ && !files.interfaces.contains file then n else key n
      own := own.withCall n target c
      unless private_ do public_ := public_.withCall n target c
    let mut tables := out.tables
    let numeric := provider.tables.insertMany frame.privateTables
    for (n,kind) in numeric do
      let id ← match own.tables[n]? with
        | some id => pure id
        | none =>
          let [root,field] := n.splitOn "." | continue
          let some parent := ns.own.tables[root]? | continue
          let id := (Surface.ColumnName.mk parent field).worker
          own := {own with tables := own.tables.insert n id}
          if public_.tables.contains root then public_ := {public_ with tables := public_.tables.insert n id}
          pure id
      let kind := kind.mapOffsets (fun offsets => own.tables.getD offsets offsets)
      tables := tables.insert id kind
    let calls := out.calls.publish provider.calls (fun n => own.procedures.getD n n)
    return {calls,tables,headers := out.headers.insert file provider,preparedFrames,
            own := out.own.insert file own,public_ := out.public_.insert file public_,
            codes := (out.codes.includeDirect provider.codes).includeDirect frame.privateCases,
            shapes := out.shapes.insertMany provider.shapes.direct}

/-- An explicit procedure parameter can be supplied by another root.
    Count identities, so re-exporting the same worker cannot create ambiguity. -/
def HeaderProviders.compose (p : HeaderProviders) (files : Files) : Except String Files := do
  let mut names := files.names
  for (file,env) in p.headers do
    if env.calls.bindings.isEmpty then continue
    let mut scope := names.getD file {}
    for n in env.calls.bindings do
      let collect := fun (keys : Std.HashSet String) _ (exports : FileExports) =>
        exports.procedures[n]?.elim keys keys.insert
      let keys := files.exports.fold collect (files.moduleExports.fold collect {})
      match keys.toList with
      | [target] => scope := {scope with procedures := scope.procedures.insert n target}
      | [] => throw s!"{file}: no public provider for 'import proc {n}'"
      | _ => throw s!"{file}: multiple providers for 'import proc {n}'"
    names := names.insert file scope
  return {files with names}

/-- Derive public alias layouts from the complete nominal index. -/
def HeaderProviders.resolveShapes (providers : HeaderProviders)
    (names : Surface.Frame.ChildNames) : Std.HashMap String Surface.Frame.RecordShape := Id.run do
  let calls := providers.calls
  let mut shapes := providers.shapes
  for declaration in calls.aliases do
    let ["type",lhs,_,_] := declaration.words | continue
    let .ok (name,params) := Core.declaredName lhs | continue
    if shapes.contains name then continue
    let some aliases := calls.aliasScope | continue
    let .ok scope := aliases.get | continue
    let .ok target := scope.resolve params lhs | continue
    let visible : Surface.Frame.RecordShapes := {indirect := some fun k => shapes[k]?}
    let expanded := visible.add ["type",lhs,"=",target.spelling]
    if let some shape := expanded.direct[name]? then
      shapes := shapes.insert name shape
  for (name,shape) in shapes do
    if shape.selectors.ordered.any (·.1 == "*") then
      shapes := shapes.insert name (shape.resolveSelectors names)
  return shapes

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
      for (n,_) in (p.preparedFrames.getD file {}).privateTables do
        if let some key := ns.own.tables[n]? then privateOrigins := privateOrigins.insert key file
      defs := defs.insert file (ns.definition env.calls.methods)
    if !entries.isEmpty then implementations := implementations.push (ns,env.calls)
  -- A generated implementation can use another file's private interface.
  -- Finish all template scopes before indexing the receiver bindings.
  let calls := {calls with privateCalls,definitions := defs}
  for (ns,provider) in implementations do
    let local_ := {calls with own := provider.own,protocols := provider.protocols}
    associated := local_.indexImplementations (ns.interface? calls) provider.implementations associated (Targets.bound ∘ ns.symbol)
  let workers := if defs.isEmpty then {} else p.tables.insertMany seed.tables.workers
  return {calls with associated,tables := {workers,privateOrigins}}

/-- An instantiated family can name a sibling type or catalog. Other templates
    from the same file continue to see the original declarations. -/
def FrameSource.generatedBindings (input : FrameSource) (own : FileExports) (defs : ExportIndex) :
    Std.HashMap Nat FileExports := Id.run do
  let some e := input.expansion | return {}
  let siblings : FileExports := {nominals := own.nominals, codes := own.codes, tables := own.tables, inherent := own.inherent}
  let mut sites := input.scope.calls.tables.sites
  for (name,id) in own.nominals do
    if let some h := (input.scope.calls.typeOrigins.getD id []).head? then
      sites := sites.insert name h.number
  let mut result : Std.HashMap Nat FileExports := {}
  for (name,line) in sites do
    let some ⟨file,some at_,_⟩ := e.sites[line-1]?.bind (·.owner? 1) | continue
    let some owner := result[at_]? <|> defs[file]? | continue
    result := result.insert at_ (owner.select siblings name name)
  return result

/-- Project each file's lexical calls and rows onto shared declaration indexes. -/
def HeaderProviders.imports (providers : HeaderProviders) (files : Files) (plan : HeaderPlan)
    (seed : Surface.Frame.Callables) (symbol : String → String → String) : Std.HashMap String FrameInterface :=
  let headers := providers.headers
  let peerLayouts : Std.HashMap String Surface.Frame.RecordShapes := headers.fold (fun layouts file provider =>
    provider.shapes.peerLayouts.foldl (fun views (peer,decl) =>
      let target := peerPath file peer
      views.insert target ((views.getD target {}).declare decl)) layouts) {}
  let names := providers.calls.childNames {}
  let shapes := providers.resolveShapes names
  let selectedNames := shapes.fold (fun keys _ shape => shape.indexSelectors keys) {}
  let catalog := Thunk.pure providers.codes
  plan.scopes.foldl (init := {}) fun imported (file,paths) =>
    let ns := files.names.getD file {}
    let scope : Surface.Frame.FileScope :=
      {paths,symbolPrefix := files.symbolFor symbol file "",packageTypes := seed.typeOrigins,
       qualifiers := (files.importPlan.scopes.getD file {}).qualifiers,
       names := ns.procedures}
    let calls := ns.calls (providers.calls.forFile file scope)
    let instances := providers.preparedFrames[file]?.elim {} (·.generatedBindings ns.own calls.definitions)
    let calls := {calls with instances,nominals := calls.nominals.insertMany (plan.dimensions.getD file {})}
    let layouts : Surface.Frame.RecordShapes := {indirect := some (fun id => shapes[id]?), selectedNames}
    let layouts := (peerLayouts[file]?).elim layouts layouts.includeDirect
    imported.insert file {calls,shapes := layouts,templates := plan.templates file,
                          inputs? := (plan.bindings file).inputs?, tables := ns.selectTables providers.tables,
                          codes := ns.catalog catalog true}

/-- Publish declarations and prepare the bodies using the resolved
    file scopes. Packages can supply their own module members first. -/
def Files.bindHeaders (files : Files) (focus : Option String)
    (seed : Surface.Frame.Callables) (symbol : String → String → String)
    (types : String → Surface.Frame.TypeNames) (codes : Surface.Frame.Codes)
    (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool) :
    Except String Files := do
  let includeAll := !files.owners.isEmpty || files.texts.length > 1 || !seed.own.isEmpty
  let callers := files.texts.filterMap fun (file,src) =>
    if includeAll || focus == some file || needsFrameImports src then some file else none
  if callers.isEmpty then return files
  let plan ← files.planHeaders callers templates codes types symbol
  let files := plan.files
  -- Repeated imports can offer different local names for one declaration.
  let seedCalls := ({} : Surface.Frame.Callables).publish seed
  let providers ← files.readProviders seedCalls symbol plan.sources plan.bindings
  let providers := {providers with calls := providers.calls.bindAliases}
  let files ← files.bindExports providers.own providers.public_ (some providers.calls)
  let files ← providers.compose files
  let providers := {providers with calls := providers.bindCalls files seed,codes := codes.includeDirect providers.codes}
  let imported := providers.imports files plan seed symbol
  let pending := providers.preparedFrames.fold (fun batch file p =>
    if p.inferred.isEmpty then batch else (file,p) :: batch) []
  let (resolved,templates) ← resolveExpressions (imported.getD · {}) pending
  let prepared := resolved.foldl (fun frames (file,types) =>
    frames.modify file (·.typed types)) providers.preparedFrames
  let imported := templates.elim imported fun privateCalls =>
    imported.map fun _ scope => {scope with calls.privateCalls := privateCalls}
  let readerInputs? : Option ReaderInputs := if retainReaderTypes then
    some ⟨plan.bindings, .ofList (plan.sources.map fun input => (input.file,input.codes))⟩
    else none
  return {files with frameImports := imported, preparedFrames := prepared, publicCalls := providers.calls, readerInputs?}

/-- A file sees the public declarations in its own import closure.
    A package can additionally supply explicit implementation bindings. -/
def Files.bindFrameImports (files : Files) (focus : Option String := none)
    (seed : Surface.Frame.Callables := {}) (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) (codes : Surface.Frame.Codes := {})
    (templates : Surface.Frame.DeclarationFamilies := {}) (retainReaderTypes := false) :
    Except String Files := do
  let files ← files.bindFileNames symbol
  files.bindHeaders focus seed symbol types codes templates retainReaderTypes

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
