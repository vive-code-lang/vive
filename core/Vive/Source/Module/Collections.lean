-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Module.Frame

/-! Resolve named rows and dimensions before reading procedure headers.
    Files in one import cycle share literal rows and the earlier projections. -/
namespace Vive.Source

/-- Collect named rows before generating declarations. Only visible rows
    from declaration sections contribute to the catalog. -/
def codeHeaders (file : String) (rows : Array Rows.HeaderRow) (names : FileExports)
    (expansion : Option Surface.Frame.Expansion := none) (scope : Surface.Frame.Codes := {}) : Surface.Frame.Codes :=
  let qualify := fun n => names.codes.getD n n
  rows.foldl (init := ({} : Surface.Frame.Codes)) fun state r => Id.run do
    let words := catalogWords r.slice
    let head := (nominalHeader words).2
    let (_,_,kind :: raw :: _) := recordModifiers head | return state
    let name := qualify (Text.before raw '<')
    if kind == "variant" then
      let text := r.slice.str.extract r.slice.startPos ⟨(Rows.bodyEnd r.slice.str r.after (Rows.nesting r.slice 0)).byte⟩
      let .ok d := Headers.indentedProduct file text r.number {} (indexOnly := true) | return state
      return state.includeVariant (expansion.elim d (locateDeclaration · d)).header qualify
    unless kind == "codes" do return state
    let (stop,raw) := Headers.codeDeclaration r.slice.str r.toRow.after ⟨r.number,words,file,1⟩
    let header : Line := ⟨r.number,["codes",name],file,1⟩
    let body := Surface.Frame.CodeColumns.annotate raw.body
    let d := {raw with header,body := Surface.Frame.CodeColumns.expandMembers body}
    let .ok d := Surface.Frame.FamilyColumns.read scope (expansion.elim #[] (·.sites)) r.toRow stop d | return state
    let d := expansion.elim d (locateDeclaration · d)
    let .ok (updated,_) := Surface.Frame.CodeColumns.declare state d names.codes (pending := true) | return state
    return updated

/-- Only lexical selections enter source lookup. Column cells use their
    defining file's private catalog by identity. -/
def FileNames.catalog (ns : FileNames) (index : Thunk Surface.Frame.Codes) (importsOnly := false) :
    Surface.Frame.Codes :=
  let group := fun n => if importsOnly && ns.own.codes.contains n then none else
    ns.codes[n]?.bind fun id => index.get.group? id
  let rows := fun n => if importsOnly && ns.own.tables.contains n then none else
    ns.tables[n]?.bind fun id => index.get.namedRows? id
  let products := index.map fun catalog =>
    let products := catalog.products.get
    let layouts := products.shapes
    let direct := if importsOnly then ns.own.nominals.fold (fun acc _ id => acc.erase id) layouts.direct else layouts.direct
    {shapes := {layouts with direct, captured := ns.types},headers := products.headers}
  {products, indirect := if ns.codes.isEmpty then none else some group,
   inheritedRows? := rows, provider? := fun id => index.get.group? id,
   providerRows? := fun id => index.get.namedRows? id}

/-- Table operands can refer to private, imported or generated code families.
    Index those families before reading the literal rows. -/
def tableHeaders (file : String) (rows : LocalNames.Catalog) (ns : FileNames)
    (scope : Surface.Frame.Codes) (expansion : Option Surface.Frame.Expansion := none) : Surface.Frame.Codes :=
  if ns.own.tables.isEmpty then {} else
  (rows.public_ ++ rows.private_).foldl (init := ({} : Surface.Frame.Codes)) fun state r => Id.run do
    unless staticTable r.slice && !tableProjection r.slice do return state
    let text := r.slice.str.extract r.slice.startPos ⟨(Rows.bodyEnd r.slice.str r.after).byte⟩
    let name := fun k => ns.tables.getD k k
    match Surface.Frame.LiteralTable.read file text r.number name scope with
    | .ok d => return state.includeTable (expansion.elim d (locateDeclaration · d))
    | .error issue =>
      let ["static","table",key] := catalogWords r.slice | return state
      return {state with staticTables := state.staticTables.insert (name (memberName key)) (.invalid issue)}

def readCatalog (file : String) (rows : LocalNames.Catalog) (ns : FileNames)
    (expansion : Option Surface.Frame.Expansion := none) (scope : Surface.Frame.Codes := {}) : Surface.Frame.Codes :=
  if ns.own.codes.isEmpty && ns.own.tables.isEmpty then {} else
  let names := ns.toFileExports
  let books := (codeHeaders file rows.public_ names expansion scope).includeDirect (codeHeaders file rows.private_ names expansion scope)
  match expansion with
  | none => books
  | some source =>
    let local? := fun k => (ns.codes[k]?.bind books.group?) <|> scope.group? k
    let visible := Surface.Frame.CodeProjection.fragmentScope {scope with indirect := some local?} source
    {books with staticTables := (tableHeaders file rows ns visible expansion).staticTables}

/-- Keep the authored text and the imported rows that produced its
    expansion together. An expansion error is reported by the header reader. -/
structure ExpandedSource where
  file : String
  source : String
  codes : Surface.Frame.Codes
  expansion : Except String (Option Surface.Frame.Expansion)

def ExpandedSource.expansion? (s : ExpandedSource) := s.expansion.toOption.join

private def expand (providers : Surface.Frame.Collection.Providers) (file source : String) (families : Surface.Frame.TemplateScope)
    (codes : Surface.Frame.Codes) : ExpandedSource :=
  {file,source,codes,expansion := expandFrame (some file) source families codes providers}

structure ExpandedFiles where
  files : Files
  sources : List ExpandedSource
  catalog : Thunk Surface.Frame.Codes
  issued : Std.HashMap String Issued

private def declarations (row : Substring) :=
  Bodies.isNamespace row || projectedCollection row ||
    Surface.Frame.FamilyDirective.applies row || Surface.Frame.FamilyDirective.selection row

private def Files.declarationSources (files : Files) :=
  Std.HashMap.ofList (files.texts.filter fun (_,src) => Rows.any src declarations)

/-- Literal copies do not read prior publications. Use the expansion
    pass's own classifier to keep those siblings in one batch. -/
private def Files.readsCollections (files : Files) (file src : String) := Id.run do
  let doc := files.providers.read file src
  for i in [:doc.lines.size] do
    match Surface.Frame.FamilyPass.classify (doc.hidden.contains (i+1)) doc.lines[i]! with
    | .project | .instance_ => return true
    | .selection =>
      let .ok (.literal _) := Surface.Frame.FamilyPass.selection file doc.lines doc.hidden.contains i | return true
      pure ()
    | .hidden | .lookup | .definition | .literal => pure ()
  return false

/-- Sibling ordering needs both a generating file and a consumer. -/
def Files.importOrder (files : Files) (pending := files.declarationSources) :=
  files.dependencyBatches fun file => pending.size > 1 && pending[file]?.any (files.readsCollections file)

/-- Local directives read preceding declarations. A literal selector in
    an imported template uses its provider's source or packed bindings. -/
def Files.headerCatalog (files : Files) (index : Thunk Surface.Frame.Codes) (file : String) (importsOnly := true) :=
  let codes := (files.names.getD file {}).catalog index importsOnly
  let names := files.names
  let packed := files.templateBindings
  {codes with caller? := some file, declaration? := fun owner => if owner == file then none else
    names[owner]?.map FileNames.toFileExports <|> packed[owner]?}

private def Files.standalone (files : Files) := files.owners.isEmpty && files.moduleExports.isEmpty

abbrev ProductImages := List (String × Surface.Frame.Expansion × Issued × LocalNames.Members)

private def Files.productReader (files : Files) (catalog : Surface.Frame.Codes)
    (generated : ProductImages) (imports : Option Reachable.Paths) (self : Option String := none) :
    Analysis.NameIndex Headers.ProductIndex :=
  let prior := catalog.products.get
  let images := Std.HashMap.ofList generated
  -- Manifest siblings can share layouts without an import edge.
  let inventory := files.inventories.foldl (init := prior.headers.get) fun acc (file,data) =>
    if self.any (· == file) || imports.any (fun paths => !paths.contains file) then acc else
    let names := (files.names.getD file {}).types
    let codes := files.headerCatalog (.pure catalog) file false
    match images[file]? with
    | none => acc.read file data.nominal names codes none {}
    | some (e,issued,rows) =>
      acc.read file rows names (Surface.Frame.CodeProjection.fragmentScope codes e) e issued
  if inventory.shapes.peerLayouts.isEmpty then
    let shared := inventory.index
    ⟨fun _ => shared⟩
  else ⟨fun owner =>
    let admitted := inventory.shapes.peerLayouts.foldl (fun current (peer,d) =>
      if d.header.file.any (fun file => peerPath file peer == owner) then current.declare d else current)
      inventory.shapes
    Headers.Products.index {inventory with shapes := admitted}⟩

private def Files.importReader (files : Files) (catalog : Surface.Frame.Codes) (generated : ProductImages)
    (keys : List String) : Analysis.NameIndex Headers.ProductIndex :=
  let imports := Reachable.visit files.dependencies {} keys
  let shared := Core.deferredIndex fun _ => files.productReader catalog generated imports
  ⟨fun client =>
    let reader := if imports.contains client then files.productReader catalog generated imports client else shared.get
    reader.get client⟩

/-- Each cached reader equals the uncached view of the same import roots. -/
private def readers (component : List String) (keys : String → List String) (read : List String → Thunk α) :
    Std.DHashMap (List String) fun k => {view // view = read k} :=
  component.foldl (init := {}) fun slots client =>
    let k := keys client
    slots.insertIfNew k ⟨read k,rfl⟩

/-- Rebind imports and generated aliases in the current graph. Only
    standalone imports share readers. Peer grants stay with the client. -/
def Files.expansionIndex (files : Files) (index : Thunk Surface.Frame.Codes)
    (generated : ProductImages) (component : List String := []) : Analysis.NameIndex (Thunk Surface.Frame.Codes) :=
  let deps := fun f => files.dependencies.getD f []
  let read := fun keys => index.map fun catalog => files.importReader catalog generated keys
  let select := Core.deferredIndex fun _ => readers component deps read
  ⟨fun client => index.map fun catalog =>
    let products := Thunk.mk fun _ =>
      let view := if !files.standalone then files.productReader catalog generated none client
        else if component.tail.isEmpty then files.importReader catalog generated (deps client)
        else
          let k := deps client
          ((select.get.get? k).getD ⟨read k,rfl⟩).val.get
      view.get client
    {catalog with products}⟩

def Files.literalBooks (files : Files) (external : Surface.Frame.Codes) :=
  let books := files.inventories.foldl (init := external) fun acc (file,data) =>
    acc.includeDirect (readCatalog file data.catalog (files.names.getD file {}))
  let tables := files.inventories.foldl (init := books.staticTables) fun acc (file,data) =>
    let ns := files.names.getD file {}
    acc.insertMany (tableHeaders file data.catalog ns (ns.catalog (.pure books))).staticTables
  {books with staticTables := tables}

/-- Files in one component see the same imported literals and earlier
    projections. Commit their generated names together before expanding
    dependent files. Each body reuses its original expansion. -/
def Files.expandHeaders (files : Files) (templates : String → Surface.Frame.TemplateScope)
    (external : Surface.Frame.Codes) (symbols : FileSymbols) : Except String ExpandedFiles := do
  let pending := files.declarationSources
  let literal := Thunk.mk fun _ => files.literalBooks external
  let mut generated := []
  let mut index := literal
  let mut bound := files
  let mut prepared : Std.HashMap String ExpandedSource := {}
  let mut issued := {}
  unless pending.isEmpty do
    let original := Analysis.toMapArray files.inventories id
    let standalone := files.standalone
    let groups := files.importOrder pending
    let plans := Thunk.mk fun _ => files.importPlan.byBatch groups
    let entry := files.texts.head?.map Prod.fst
    let mut refresh := false
    for component in groups do
      if refresh then bound := bound.bindGroup plans component symbols
      let visible := bound.expansionIndex index generated component
      let mut changes := #[]
      for file in component do
        let some src := pending[file]? | continue
        let codes := bound.headerCatalog (visible.get file) file
        let input := expand files.providers file src (templates file) codes
        prepared := prepared.insert file input
        if let some e := input.expansion? then changes := changes.push (file,e,LocalNames.inventory e.source)
      if changes.isEmpty then continue
      let mut updated := #[]
      for (file,e,data) in changes do
        let own := issuedDeclarations e data
        issued := issued.insert file own
        generated := (file,e,own,data.nominal) :: generated
        unless original[file]?.any data.sameNames do updated := updated.push (file,data)
      if !updated.isEmpty then
        -- A shared package or new entry types can affect every source scope.
        refresh := standalone && !updated.any (fun e => some e.1 == entry)
        if refresh then bound := bound.bindGroup plans component symbols updated
        else bound ← bound.bindData symbols updated
      let names := bound.names
      index := index.map fun scope => changes.foldl (init := scope) fun acc (file,e,declared) =>
        let codes := bound.headerCatalog (.pure scope) file
        let data := readCatalog file declared.catalog (names.getD file {}) e {codes with issued := .pure (issued.getD file {})}
        {acc with direct := acc.direct.insertMany data.direct, staticTables := acc.staticTables.insertMany data.staticTables}
  let sources := files.texts.map fun (file,src) =>
    match prepared[file]? with
    | some input => input
    | none =>
      let visible := (bound.expansionIndex index generated).get file
      expand files.providers file src (templates file) (bound.headerCatalog visible file)
  return ⟨bound,sources,index,issued⟩

/-- An instance may use its own sibling types and catalogs. A separate
    template from the same provider still sees the provider's declarations.
    Build the environments only if a dimension or worker uses them. -/
def generatedBindings (issued : Issued) (own : FileExports)
    (declared? : String → Option FileExports) : Thunk (Std.HashMap Surface.Frame.FamilyInstance FileExports) := Thunk.mk fun _ =>
  let add := fun (sites : Issuers) (siblings : FileExports) (initial : Std.HashMap Surface.Frame.FamilyInstance FileExports) =>
    sites.foldl (init := initial) fun out name src =>
      match src.call? with
      | none => out
      | some (file,at_) => out.alter at_ fun prior => (prior <|> declared? file).map (·.select siblings name name)
  let typed := add issued.nominal {nominals := own.nominals, inherent := own.inherent} {}
  add issued.tables {tables := own.tables} (add issued.codes {codes := own.codes} typed)

def ExpandedFiles.dimensions (expanded : ExpandedFiles) (books : String → Surface.Frame.Codes) :
    Std.HashMap String Surface.Frame.TypeNames := Id.run do
  let mut result := {}
  for input in expanded.sources do
    let ns := expanded.files.names.getD input.file {}
    let catalog := Thunk.mk fun _ =>
      let codes := books input.file
      input.expansion?.elim codes fun e =>
        let declaration? := input.codes.declaration?
        let issued := expanded.issued.getD input.file {}
        let instances := generatedBindings {issued with nominal := {}} ns.own declaration?
        Surface.Frame.CodeProjection.fragmentScope {codes with declaration?} e instances
    let names := Headers.dimensions (input.expansion?.elim input.source (·.source)) catalog ns.codes.contains input.expansion?.isSome
    if !names.isEmpty then result := result.insert input.file names
  return result

end Vive.Source
