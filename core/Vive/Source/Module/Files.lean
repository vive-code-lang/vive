-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Analysis.Tables
import Vive.Core.DeferredIndex
import Vive.Source.FileNames
import Vive.Source.FrameSource
import Vive.Surface.Frame.Family.Collection
import Vive.ControlFlow.Forest

/-! A snapshot retains physical files, lexical dependencies and their original
    import order. These names and edges also determine visibility on replay. -/
namespace Vive.Source

abbrev Texts := List (String × String)
abbrev FamilyMap := Std.HashMap String Surface.Frame.DeclarationFamilies

/-- Replaying an edited header needs the original imports. The body scope
    also includes local tables whose expanded line numbers may differ. -/
structure ReaderInputs where
  bindings : String → HeaderBindings
  imports : Std.HashMap String Surface.Frame.Codes
  layouts : Surface.Frame.RecordShapes

structure Files where
  /-- Lexical inputs in visitation order. -/
  texts : Texts := []
  /-- Exact spellings captured before the comment pass. -/
  sourceTexts : Texts := texts
  dependencies : Std.HashMap String (List String) := {}
  /-- Redirected physical requests paired with their selected source or implementation. -/
  aliases : Array (String × String) := #[]
  /-- The loader found only direct sibling imports. Replayed texts can include standard names. -/
  localImports : Bool := false
  names : Std.HashMap String FileNames := {}
  inventories : Array (String × LocalNames.Inventory) := #[]
  preambles : Std.HashMap String ImportHeader := {}
  owners : Symbols := {}
  interfaces : Std.HashSet String := {}
  moduleExports : ExportIndex := {}
  exports : ExportIndex := {}
  importPlan : ImportPlan := {}
  families : FamilyMap := {}
  providers : Surface.Frame.Collection.Providers := {}
  /-- Private definition scopes of templates supplied by package images. -/
  templateBindings : ExportIndex := {}
  preparedFrames : Std.HashMap String FrameSource := {}
  /-- Retain the original header scope only for source replacement trials. -/
  readerInputs? : Option ReaderInputs := none
  frameImports : Std.HashMap String FrameInterface := {}
  publicCalls : Surface.Frame.Callables := {}

/-- Keep namespace directories when copying named imports. -/
def Files.moduleRoots (files : Files) : Array String := Id.run do
  if files.localImports then return #[]
  let mut roots := #[]
  for (file,_) in files.texts do
    unless files.dependencies.contains file do continue
    let dir := (System.FilePath.mk file).parent.getD "."
    let root := moduleRoot dir (files.preambles[file]?.bind (·.owner?))
    if dir != root && !roots.contains root.toString then roots := roots.push root.toString
  return roots

/-- A symlink can switch between two files already in the captured texts. -/
def Files.sourceSnapshot (files : Files) := (files.sourceTexts,files.aliases)

def Files.sourcePaths (files : Files) : Array String :=
  files.texts.foldl (fun paths row => paths.push row.1) (files.aliases.map Prod.fst)

/-- Recover import rows, qualifiers and selected paths from the snapshot. -/
def Files.importsAt (files : Files) (file src : String) : Array (FileImport × String) :=
  let deps := files.dependencies.getD file []
  if deps.isEmpty then #[] else
  let rows := match files.preambles[file]? with
    | some head => head.items
    | none => fileImports src
  importBindings rows deps

/-- Manifest units can share an owner. A standalone file owns its own scope. -/
def Files.owner (files : Files) (file : String) := files.owners.getD file file

/-- Prepare a shared scope once for each owner, including siblings that
    name the same manifest unit. -/
def sharedScopes (owners : List String) (view : String → α) : Analysis.NameIndex α :=
  if owners.isEmpty then ⟨view⟩ else
  let cache := owners.foldl (init := ({} : Std.DHashMap String fun n => {v // v = view n})) fun seen n =>
    if seen.contains n then seen else seen.insert n ⟨view n,rfl⟩
  ⟨fun n => match cache.get? n with | some hit => hit.val | none => view n⟩

abbrev FileSymbols := Analysis.NameIndex (Analysis.NameIndex String)

def FileSymbols.plain : FileSymbols := ⟨fun _ => ⟨id⟩⟩

/-- A file imported through a dotted standard name keeps that name
    when the SDK moves. Other imported files use relative paths. -/
def Files.installedModules (files : Files) : Symbols := Id.run do
  let mut names := {}
  unless files.localImports do
    for (path,src) in files.texts do
      for (dep,file) in files.importsAt path src do
        if dep.standard then names := names.insertIfNew file dep.name
  return names

def Files.modulePrefixes (files : Files) (dir : System.FilePath) : Analysis.NameIndex String :=
  let installed := files.installedModules
  ⟨fun file => match installed[file]? with
    | some name => "#`module_std_" ++ Identifier.component (name.drop 4) ++ "_"
    | none => FileNames.modulePrefix (relativeImport file dir)⟩

/-- Manifest units use their package’s symbol mapping. -/
def Files.symbolsFor (files : Files) (symbol : FileSymbols := FileSymbols.plain) : FileSymbols :=
  if !files.owners.isEmpty then symbol else
  match files.texts with
  | [] => FileSymbols.plain
  | (root,_) :: deps =>
    let dir := (System.FilePath.mk root).parent.getD "."
    sharedScopes (deps.map Prod.fst) (scope root (files.modulePrefixes dir))
where
  scope (root : String) (prefixes : Analysis.NameIndex String) (file : String) : Analysis.NameIndex String :=
    if root == file then ⟨id⟩ else
    let stem := prefixes.get file
    ⟨(stem ++ ·)⟩

def Files.planImports (files : Files) : Except String ImportPlan := do
  let mut plan : ImportPlan := {}
  for (file,src) in files.texts do
    let imports := files.importsAt file src
    if let some name := files.preambles[file]?.bind (·.owner?) then
      if files.owners[file]?.any (· != name) then throw s!"{importSite file 1}: expected module '{files.owners[file]!}'"
    for (row,dep) in imports do
      if !row.relative && (files.preambles[dep]?.bind (·.owner?)).any (· != row.name) then
        throw s!"{importSite file row.line}: expected module '{row.name}'"
    plan ← plan.add file (files.owner file) imports fun row dep =>
      let label := if files.moduleExports.contains dep then row.label
        else relativeImport dep ((System.FilePath.mk file).parent.getD ".")
      (files.owner dep,label)
  plan.order

/-- A re-export can name a transparent alias without exporting its target.
    Selection uses the alias ID, while receiver lookup uses the nominal ID. -/
private def receiverAliases (units declarations published : ExportIndex)
    (calls : Surface.Frame.Callables) : ExportIndex := Id.run do
  let some prepared := calls.aliasScope | return units
  let mut methods := units.fold (fun acc _ src => FileExports.overlay acc src.inherent) {}
  -- A private nominal can escape through a public alias. Only its defining
  -- file supplies methods, and only through its public workers.
  for (file,own) in declarations do
    let src := published.getD file {}
    if src.procedures.isEmpty || src.nominals.size == own.nominals.size then continue
    let privateTypes := own.nominals.filter fun name _ => !src.nominals.contains name
    let extra : FileExports := {nominals := privateTypes, procedures := src.procedures}
    methods := FileExports.overlay methods extra.indexMethods.inherent
  if methods.isEmpty then return units
  let .ok types := prepared.get | return units
  return units.map fun _ src => Id.run do
    let mut inherent := src.inherent
    for (_,key) in src.nominals do
      let some (_,ty) := types.alias? key | continue
      inherent := inherent.erase key
      let .named target _ := ty.referent | continue
      let some members := methods[target]? | continue
      inherent := (inherent.insert key members).insert target members
    return {src with inherent}

def ImportScope.names (scope : ImportScope) (units : ExportIndex) (initial own published : FileExports)
    (entryTypes : Symbols) (shared : QualifiedImports units := {}) : FileNames :=
  let lexical := (scope.bind units initial shared).merge own
  {toFileExports := {lexical with imports := scope.labels,selections := scope.selectedNames},types := {bindings := lexical.nominals,entryTypes},own,published}

/-- A constructor and a callable cannot compete for the same source name. -/
def FileNames.checkConstructors (api : FileNames) (calls : Surface.Frame.Callables)
    (owner visibility : String) (keys : Symbols) (local_ : Std.HashMap String Surface.Frame.Callable := {}) :
    Except String Unit := do
  if api.protocols.size + api.procedures.size < keys.size &&
      api.protocols.keys.all (!keys.contains ·) && api.procedures.keys.all (!keys.contains ·) then return
  for (name,key) in keys do
    -- An inline dynamic receiver declares its own method group.
    let group := api.protocols[name]?
    let method := (group.bind List.head?).bind fun m =>
      local_[name ++ "_" ++ m]? <|> api.interface? calls name
    let protocol := group.isSome && !method.any (·.frame.openReceiver?.isSome)
    if !protocol && !api.procedures.contains name then continue
    if (calls.byteDeclaration? key).isSome then continue
    let member := if protocol then method else local_[name]? <|> calls.shared[api.symbol name]?
    let kind := if protocol then "interface" else "procedure"
    let conflict := s!"{visibility}{kind} '{name}' conflicts with a {visibility}type"
    let origin := member.bind (·.origin.file)
    let file := (calls.typeOrigins.getD key []).head?.bind (·.file)
    if visibility.isEmpty && origin.any (· != owner) && file.any (· != owner) then
      throw s!"{owner}: {conflict}. Give one import a different name."
    let site := (member.map (·.origin.location)).getD owner
    let peer := if origin == file then "" else file.elim "" (" in " ++ ·)
    throw s!"{site}: {conflict}{peer}. Rename one declaration."

/-- Concatenate published declarations of sibling files before resolving
    re-exports. Private interface members are visible only to siblings. -/
def Files.bindExports (files : Files) (declarations published : ExportIndex)
    (complete : Option Surface.Frame.Callables := none) : Except String Files := do
  let mut units := files.moduleExports
  for (_,owner) in files.owners do units := units.erase owner
  let mut internal : ExportIndex := {}
  for (file,_) in files.texts do
    let owner := files.owner file
    let public_ := published.getD file {}
    units := units.insert owner ((units.getD owner {}).merge public_)
    if files.interfaces.contains file then
      internal := internal.insert owner ((internal.getD owner {}).merge (declarations.getD file {}))
  if let some calls := complete then
    -- Source and packed module APIs obey the same rule for constructors.
    for (owner,members) in units do
      let api : FileNames := {toFileExports := members}
      api.checkConstructors calls owner "public " members.nominals
    for owner in Std.HashSet.ofList (files.texts.map (files.owner ·.1)) do
      units := units.insert owner (units.getD owner {}).indexMethods
  let base := units
  units := files.importPlan.publish units
  units := complete.elim units (receiverAliases units declarations published)
  let scopes := sharedScopes files.owners.values fun owner =>
    let public_ := units.getD owner {}
    let shared := (base.getD owner {}).merge (internal.getD owner {})
    (public_,shared,public_.merge shared)
  let qualified := files.importPlan.sharedImports units
  let mut names := {}
  let mut exports := {}
  let mut moduleExports := files.moduleExports
  -- A standalone entry keeps its external names. Share its nominal
  -- index so other files can distinguish those names from their own.
  let entry := if files.owners.isEmpty then files.texts.head?.map Prod.fst else none
  let entryTypes := entry.elim {} fun path => (declarations.getD path {}).nominals
  for (file,_) in files.texts do
    let owner := files.owner file
    let (public_,shared,initial) := scopes.get owner
    let own := declarations.getD file {}
    let scope := files.importPlan.scopes.getD file {}
    let current := scope.names units initial own (published.getD file {}) (if entry == some file then {} else entryTypes) qualified
    if let some calls := complete then
      scope.check units file owner shared own current.toFileExports fun key => (calls.byteDeclaration? key).isSome
    names := names.insert file current
    exports := exports.insert file public_
    if files.owners.contains file then moduleExports := moduleExports.insert owner public_
  return {files with names,exports,moduleExports}

/-- Nominal identities are required before reading any procedure signature.
    Revisit generated declarations after expanding the source templates. -/
def Files.dataExports (files : Files) (symbols : FileSymbols)
    (file : String) (declared : LocalNames.Inventory) : FileExports × FileExports :=
  let key := (symbols.get file).get
  let label? := if !files.owners.contains file then none else some <| Thunk.mk fun _ =>
    let dir := (System.FilePath.mk files.texts.head!.1).parent.getD "."
    "@" ++ relativeImport file dir ++ "#"
  let localKey := fun n => key (label?.elim n (·.get ++ n))
  let add (tables : Symbols × Symbols) name target (public_ : Bool) :=
    let (own,pub) := tables
    (own.insert name target, if public_ then pub.insert name target else pub)
  -- Qualification must leave invalid spellings for the declaration reader.
  let select (members : LocalNames.Members) (group : String → String := id) :=
    members.foldl (init := ({}, {})) fun m (n,visible,_) =>
      let target := if !Identifier.valid n true then n else if visible then key n else localKey n
      add m (group n) (group target) visible
  let (ns,publicNames) := select declared.nominal
  -- An imported file must select even a frame declared by the entry file.
  let (ns,publicNames) := declared.frames.foldl (init := (ns,publicNames)) fun (own,pub) n =>
    let symbol := own.getD n n
    let target := frameKey symbol
    if target == symbol then (own,pub) else
    (own.insert n target, if pub.contains n then pub.insert n target else pub)
  let (cs,publicCodes) := select declared.codes
  let (ts,publicTables) := select declared.tables
  let groups := select declared.inputs Surface.Frame.Logical.publicKey
  let (inputs,publicInputs) := (files.families.getD file {}).fold (init := groups) fun m n d =>
    add m n (if d.exported then key n else localKey n) d.exported
  ({nominals := ns,codes := cs,tables := ts,templates := inputs},
   {nominals := publicNames,codes := publicCodes,tables := publicTables,templates := publicInputs})

abbrev FamilyInventory := FamilyMap × Surface.Frame.Collection.Providers

def FamilyInventory.read (available : FamilyInventory) (input : String × String) : Except String FamilyInventory := do
  let (file,src) := input
  if Rows.any src Surface.Frame.FamilyDirective.defines then
    let doc := Surface.Frame.Collection.document file src
    let defs ← doc.definitions.get
    return (available.1.insert file defs,available.2.insert file ⟨src,doc,rfl⟩)
  else return available

def Files.discoverFamilies (files : Files) := files.texts.foldlM FamilyInventory.read ({},{})

def Files.availableFamilies (files : Files) : Except String FamilyMap :=
  files.discoverFamilies.map Prod.fst

def Files.bindData (files : Files) (symbols : FileSymbols)
    (changes : Array (String × LocalNames.Inventory)) : Except String Files := do
  if changes.isEmpty then return files
  let mut own := files.names.map fun _ e => e.own
  let mut published := files.names.map fun _ e => e.published
  for (file,data) in changes do
    let (local_,public_) := files.dataExports symbols file data
    own := own.insert file local_
    published := published.insert file public_
  files.bindExports own published

def Files.bindFileNames (files : Files)
    (symbols : FileSymbols := files.symbolsFor) : Except String Files := do
  if !files.names.isEmpty then return files
  let importPlan ← files.planImports
  let defs ← files.discoverFamilies
  let inventories := files.texts.toArray.map fun (file,src) =>
    let data := match files.preambles[file]? with
      | some h => h.locals
      | none => LocalNames.inventory src
    (file,data)
  ({files with importPlan,families := defs.1,providers := defs.2,inventories} : Files).bindData symbols inventories

abbrev ImportComponents := List (List Nat)

/-- Keep component order and publish the open batch before any dependent. -/
def importBatches (graph : Array (List Nat)) : ImportComponents → List ImportComponents
  | [] => []
  | g :: gs => go gs (.ofList g) [g] []
where
  go : ImportComponents → Std.HashSet Nat → ImportComponents → List ImportComponents → List ImportComponents
    | [], _, active, done_ => (active.reverse :: done_).reverse
    | g :: gs, seen, active, done_ =>
      if g.any fun i => graph[i]!.any seen.contains then
        go gs (.ofList g) [g] (active.reverse :: done_)
      else go gs (seen.insertMany g) (g :: active) done_

/-- Put independent siblings at the same depth regardless of manifest
    order. The component forest already lists dependencies first. -/
private def byDepth (graph : Array (List Nat)) (groups : ImportComponents) := Id.run do
  let mut depth := Array.replicate graph.size 0
  for group in groups do
    let level := (group.flatMap fun i => graph[i]!).foldl (fun n dep => max n depth[dep]!) 0
    for i in group do depth := depth.set! i (level+1)
  return groups.mergeSort fun a b => depth[a.head!]! ≤ depth[b.head!]!

private def Files.layers (files : Files) (nodes : Array String)
    (members : String → List String) (resolve : String → String) (siblings := false) :=
  let positions := Std.HashMap.ofList nodes.toList.zipIdx
  let graph := nodes.map fun node => (members node).flatMap fun file =>
    (files.dependencies.getD file []).filterMap fun dep => positions[resolve dep]?
  let components := (ControlFlow.components? graph).get!
  let batches := importBatches graph (if siblings then byDepth graph components else components)
  batches.map fun batch => batch.flatten.flatMap fun i => members nodes[i]!

/-- Publish modules in dependency order. Explicit imports among a
    module's entries also order their generated declarations. -/
def Files.dependencyBatches (files : Files) (reads : String → Bool) : List (List String) :=
  let groups := files.texts.foldl (init := ({} : Std.HashMap String (List String))) fun index (path,_) =>
    let owner := files.owner path
    index.insert owner (path :: index.getD owner [])
  let batches := files.layers groups.keys.toArray (fun owner => groups[owner]!) files.owner
  if files.owners.isEmpty then batches else
  let sibling := fun file => (files.dependencies.getD file []).any fun dep =>
    files.owner file == files.owner dep
  batches.flatMap fun batch =>
    if batch.any sibling && batch.any reads then files.layers batch.toArray (fun file => [file]) id true
    else [batch]

/-- Resolve template IDs once. Local declarations take effect in the reader,
    while a nested invocation retains its defining file's complete scope. -/
def Files.templateScopes (files : Files) (available : FamilyMap)
    (external : Surface.Frame.DeclarationFamilies := {}) : Analysis.NameIndex Surface.Frame.TemplateScope :=
  if available.isEmpty && external.isEmpty then ⟨fun _ => {}⟩ else
  let registry := available.fold (fun index file defs =>
    let own := (files.names.getD file {}).own.templates
    defs.fold (fun acc name row => acc.insert (own.getD name name) row) index) external
  let bind := fun (names : Symbols) => names.filterMap fun _ target => registry[target]?
  let live := files.names
  let archived := files.templateBindings
  let keys := fun file => (live[file]?.map (·.templates)) <|> (archived[file]?.map (·.templates))
  let definitions := archived.map fun _ names => bind names.templates
  let scopes := live.map fun _ names => bind names.templates
  let definitions := definitions.insertMany scopes
  ⟨fun file =>
    let own := available.getD file {}
    let direct := (scopes.getD file {}).filter fun name _ => !own.contains name
    {direct,definitions, target := fun supplier name =>
      ((keys (supplier.getD file)).bind (·[name]?)).getD name}⟩

/-- Keep the original order of re-exports inside each dependency batch. -/
def ImportPlan.byBatch (p : ImportPlan) (groups : List (List String)) : Std.HashMap String ImportPlan :=
  if p.forwarding.isEmpty then {} else
  let ids := Std.HashMap.ofList (groups.flatMap fun g => g.map (fun file => (file,g.head!)))
  p.forwarding.foldl (init := {}) fun map item => map.alter (ids.getD item.1 item.1) fun old =>
    some {forwarding := (old.getD {}).forwarding.push item}

/-- Bind the current batch against earlier publications. When any member
    generates declarations, cyclic peers also see their new public names. -/
def Files.bindGroup (files : Files) (plans : Thunk (Std.HashMap String ImportPlan)) (group : List String)
    (symbols : FileSymbols) (changes : Array (String × LocalNames.Inventory) := #[]) : Files := Id.run do
  let mut names := files.names
  for (file,data) in changes do
    let (own,published) := files.dataExports symbols file data
    names := names.alter file fun old => some {old.getD {} with own,published}
  let mut units := files.exports
  for file in group do units := units.insert file (names.getD file {}).published
  let exports := (plans.get.getD group.head! {}).publish units
  for file in group do
    let before := names.getD file {}
    let scope := files.importPlan.scopes.getD file {}
    let shared := if files.interfaces.contains file then before.published.merge before.own else before.published
    let initial := (exports.getD file {}).merge shared
    names := names.insert file (scope.names exports initial before.own before.published before.types.entryTypes)
  return {files with names,exports}

end Vive.Source
