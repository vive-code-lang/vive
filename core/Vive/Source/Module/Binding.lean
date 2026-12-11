-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Collections
import Vive.Source.InputGroups

/-! Build lexical scopes from the captured graph. Bind public input groups
    and headers before selecting statements or translating any body. -/
namespace Vive.Source

abbrev HeaderScopes := String → HeaderBindings

/-- Bind names once, then fill the original visibility index with the resolved
    inputs. Provider identity survives re-export along two public paths. -/
def Files.headerScopes (files : Files) (sources : List ExpandedSource) (types : String → Surface.Frame.TypeNames)
    (templates : Surface.Frame.DeclarationFamilies) (edges : Thunk PublicImports) :
    Except String HeaderScopes := do
  let templates := templates.filter fun _ d => d.inputs?.isSome
  let mut providers := #[]
  let mut available : FamilyMap := {}
  for input in sources do
    let file := input.file
    let e := input.expansion?
    let text := e.elim input.source (·.source)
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

private def nominalProvider? (seed : Surface.Frame.Callables)
    (index : Thunk NominalIndex) (paths : Option ImportPaths)
    (name : String) : Option String :=
  if seed.knowsType name then some name
  else index.get.lookup? (fun origin => paths.any (·.contains origin)) name

/-- Build the index once per package and share it across file readers.
    Keep the thunk outside the function that selects the current file. -/
structure NominalScope where
  index : Thunk NominalIndex
  visible : Std.HashMap String ImportPaths

def Files.nominalScope (files : Files) (sources : List ExpandedSource)
    (scopes : List (String × ImportPaths)) : NominalScope :=
  ⟨files.expandedNominals sources,.ofList scopes⟩

def Files.headerTypes (files : Files) (scope : NominalScope) (seed : Surface.Frame.Callables)
    (types : String → Surface.Frame.TypeNames) (dimensions : Std.HashMap String Surface.Frame.TypeNames)
    (file : String) : Surface.Frame.TypeNames :=
  let localTypes := (files.names[file]?.map (·.types)).getD {}
  let nominals := (localTypes.insertMany (types file)).insertMany (dimensions.getD file {})
  {nominals with provider? := nominalProvider? seed scope.index scope.visible[file]?}

/-- The mixed-package declaration pass and the body binder use the
    same lexical inputs. Each lazy index belongs to the whole source set. -/
structure HeaderPlan where
  publicImports : Thunk PublicImports
  published : String → Surface.Frame.PublishedTemplates
  templates : String → Surface.Frame.TemplateScope
  codes : String → Surface.Frame.Codes
  sources : List ExpandedSource
  dimensions : Std.HashMap String Surface.Frame.TypeNames
  scopes : List (String × ImportPaths)
  visible : Std.HashMap String ImportPaths
  bindings : HeaderScopes

def Files.planHeaders (files : Files) (available : FamilyMap) (callers : List String)
    (templates : Surface.Frame.DeclarationFamilies) (codes : Surface.Frame.Codes := {})
    (seed : Surface.Frame.Callables := {}) (types : String → Surface.Frame.TypeNames := fun _ => {}) :
    Except String HeaderPlan := do
  let publicImports := Thunk.mk fun _ => files.publicImports
  let published := files.templateProviders templates available publicImports
  let index := Thunk.mk fun _ => files.declarationIndex codes templates available published
  let families := fun file => files.importedFamilies available file templates published
  let imported := fun file => files.declarationCodes codes file index
  let sources := files.expansions families imported
  let edges := files.dependencies
  let scopes := callers.map fun file => (file, importsFor edges file)
  let scope := files.nominalScope sources scopes
  let dimensions := files.dimensions sources codes scope.index
  let nominalTypes := files.headerTypes scope seed types dimensions
  let bindings ← files.headerScopes sources nominalTypes templates publicImports
  return {publicImports,published,templates := families,codes := imported,sources,
          dimensions,scopes,visible := scope.visible,bindings}

def ExpandedSource.headers (input : ExpandedSource) (exportedOnly : Bool) (bindings : HeaderBindings) :=
  expandedHeaders input.source (some input.file) exportedOnly bindings input.expansion.get input.codes

/-- Share the first header read between name publication and statement
    selection. A repeated source path retains each provisional frame until
    the last applicable declaration enters the cache. -/
inductive HeaderDraft where
  | declared (unit : Module)
  | logical (source : String) (bindings : HeaderBindings) (codes : Surface.Frame.Codes)
      (initial : Thunk (Except String FrameSource))

def Files.headerDrafts (files : Files) (sources : List ExpandedSource) (plans : HeaderScopes) : List (String × HeaderDraft) :=
  sources.map fun input =>
    let draft := match files.declaredModule? input.file with
      | some m => HeaderDraft.declared (m.bindCounts (plans input.file).types)
      | none =>
        let bindings := plans input.file
        .logical input.source bindings input.codes (Thunk.mk fun _ => input.headers false bindings)
    (input.file,draft)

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

/-- The defining file publishes a common call index and retains the
    lexical fields and origins needed by each importer. -/
structure HeaderProviders where
  calls : Surface.Frame.Callables
  headers : Std.HashMap String FrameInterface := {}
  codes : CodeOrigins := {}
  shapes : Origins Surface.Frame.RecordShape := {}

def Files.readProviders (files : Files) (seed : Surface.Frame.Callables)
    (symbol : String → String → String) (available : FamilyMap)
    (drafts : List (String × HeaderDraft)) : Except String HeaderProviders := do
  let initial : HeaderProviders × Array (FileNames × Surface.Frame.Associations) := ({calls := seed},#[])
  let (providers,pending) ← drafts.foldlM (init := initial) fun (out,pending) (file,draft) => do
    let provider ← draft.provider
    let lexical := files.names[file]?
    let rename := lexical.elim (symbol file) fun names => (symbol file) ∘ names.declarationSymbol
    let header := {provider with calls := {}, families := available.getD file {}}
    let (publicCalls,pending) :=
      if provider.calls.associated.isEmpty then (provider.calls,pending) else
      match lexical with
      | none => (provider.calls,pending)
      | some names => ({provider.calls with associated := {}}, pending.push (names,provider.calls.publicBindings))
    return ({calls := out.calls.publish publicCalls rename,
             headers := out.headers.insert file header,
             codes := out.codes.addProvider file provider,
             shapes := provider.shapes.direct.fold (fun index n s => index.insert n (file,s)) out.shapes},pending)
  -- Resolve each group's qualifier in the file that wrote it, now that
  -- every public method has a stable declaration.
  let calls := providers.calls.bindAliases
  let associated := pending.foldl (fun acc (names,groups) =>
    Surface.Frame.Interface.index (names.interfaces calls) groups acc) calls.associated
  return {providers with calls := {calls with associated}}

/-- Public aliases can name types that the defining file's header pass
    has not seen yet. Reuse the body's reachability walk to resolve them. -/
def HeaderProviders.resolveShapes (providers : HeaderProviders) (plan : HeaderPlan)
    (names : Surface.Frame.ChildNames) : Origins Surface.Frame.RecordShape := Id.run do
  let calls := providers.calls
  let mut shapes := providers.shapes
  for declaration in calls.aliases do
    let some file := declaration.file | continue
    let ["type",lhs,_,_] := declaration.words | continue
    let .ok (name,params) := Core.declaredName lhs | continue
    if shapes.contains name then continue
    let some aliases := calls.aliasScope | continue
    let .ok scope := aliases.get | continue
    let .ok target := scope.resolve params lhs | continue
    let some paths := plan.visible[file]? | continue
    let visible : Surface.Frame.RecordShapes := {indirect := some (shapes.lookup? paths)}
    let expanded := visible.add ["type",lhs,"=",target.spelling]
    if let some shape := expanded.direct[name]? then
      shapes := shapes.insert name (file,shape)
  for (name,(file,shape)) in shapes do
    if shape.selectors.ordered.any (·.1 == "*") then
      shapes := shapes.insert name (file,shape.resolveSelectors names)
  return shapes

/-- Compute selector and row indexes once, then attach the direct
    imports and lazy transitive lookups visible from each caller. -/
def HeaderProviders.imports (providers : HeaderProviders) (files : Files) (plan : HeaderPlan)
    (seed : Surface.Frame.Callables) : Std.HashMap String FrameInterface :=
  let headers := providers.headers
  let peerLayouts : Std.HashMap String Surface.Frame.RecordShapes := headers.fold (fun layouts file provider =>
    provider.shapes.peerLayouts.foldl (fun views (peer,decl) =>
      let target := peerPath file peer
      views.insert target ((views.getD target {}).declare decl)) layouts) {}
  let names := providers.calls.childNames {}
  let shapes := providers.resolveShapes plan names
  let selectedNames := shapes.fold (fun keys _ pair => pair.2.indexSelectors keys) {}
  let rowOrigins := headers.fold RowOrigins.addProvider {}
  plan.scopes.foldl (init := {}) fun imported (file,paths) =>
    let deps := files.dependencies.getD file []
    let ns := files.names[file]?
    let scope : Surface.Frame.FileScope :=
      ⟨paths,deps,plan.publicImports,!seed.own.isEmpty,seed.typeOrigins,(ns.map (·.opened)).getD {}⟩
    let calls := providers.calls.forFile file scope
    let calls := ns.elim calls (·.calls calls)
    let calls := {calls with nominals := calls.nominals.insertMany (plan.dimensions.getD file {})}
    let env := FrameInterface.importProviders calls deps headers providers.codes paths
    let layouts := env.shapes.withChildNames names
    let layouts := if shapes.isEmpty || deps.isEmpty then layouts else
      {layouts with indirect := some (shapes.lookup? paths), selectedNames}
    let layouts := (peerLayouts[file]?).elim layouts layouts.includeDirect
    let visibleRows := if rowOrigins.isEmpty then env.codes.inheritedRows? else rowOrigins.lookup? paths
    imported.insert file {env with shapes := layouts, published := plan.published file,
                                   inputs? := (plan.bindings file).inputs?,
                                   codes := {env.codes with inheritedRows? := visibleRows}}

/-- Publish declarations and prepare the bodies using the resolved
    file scopes. Packages can supply their own module members first. -/
def Files.bindHeaders (files : Files) (focus : Option String)
    (seed : Surface.Frame.Callables) (symbol : String → String → String)
    (types : String → Surface.Frame.TypeNames) (codes : Surface.Frame.Codes)
    (templates : Surface.Frame.DeclarationFamilies) (retainReaderTypes : Bool) :
    Except String Files := do
  let includeValues := files.texts.length > 1 || !seed.own.isEmpty
  let callers := files.texts.filterMap fun (file,src) =>
    if includeValues || focus == some file || files.frames.contains file || needsFrameImports src includeValues then some file else none
  if callers.isEmpty then return files
  let available ← files.availableFamilies
  let plan ← files.planHeaders available callers templates codes seed types
  -- Repeated imports can offer different local names for one declaration.
  let seedCalls := ({} : Surface.Frame.Callables).publish seed
  let members := {seedCalls.members with providers := seedCalls.members.providers.insertMany seed.members.providers}
  let drafts := files.headerDrafts plan.sources plan.bindings
  let providers ← files.readProviders {seedCalls with members} symbol available drafts
  let imported := providers.imports files plan seed
  let preparedFrames ← bindStatements available plan.templates imported drafts
  let readerInputs? : Option ReaderInputs := if retainReaderTypes then
    some ⟨plan.bindings, .ofList (plan.sources.map fun input => (input.file,input.codes))⟩
    else none
  return {files with frameImports := imported, preparedFrames, publicCalls := providers.calls, readerInputs?}

/-- A file sees the public declarations in its own import closure.
    A package can additionally supply explicit implementation bindings. -/
def Files.bindFrameImports (files : Files) (focus : Option String := none)
    (seed : Surface.Frame.Callables := {}) (symbol : String → String → String := fun _ n => n)
    (types : String → Surface.Frame.TypeNames := fun _ => {}) (codes : Surface.Frame.Codes := {})
    (templates : Surface.Frame.DeclarationFamilies := {}) (retainReaderTypes := false) :
    Except String Files := do
  let files ← files.bindFileNames
  files.bindHeaders focus seed symbol types codes templates retainReaderTypes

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
