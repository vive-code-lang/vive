-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Module.Frame

/-! Resolve named rows and dimensions before reading procedure headers.
    Files in one import cycle share literal rows and the earlier projections. -/
namespace Vive.Source

/-- Collect named rows before generating declarations. Only visible rows
    from declaration sections contribute to the catalog. -/
def codeHeaders (file : String) (rows : Array Headers.HeaderRow) (types : Surface.Frame.TypeNames)
    (expansion : Option Surface.Frame.Expansion := none) : Surface.Frame.Codes :=
  let qualify := fun n => types.getD n n
  let initial : Surface.Frame.Codes × Surface.Frame.ColumnTypes := ({},{})
  let index := rows.foldl (init := initial) fun state r => Id.run do
    let words := lineTokens r.slice
    if staticTable r.slice && !generatedTable r.slice then
      let text := r.slice.str.extract r.slice.startPos ⟨(Rows.endIndented r.slice.str r.after).byte⟩
      let .ok d := Surface.Frame.LiteralTable.read file text r.number | return state
      let name := qualify d.header.words[2]!
      let d := {d with header := {d.header with content := .text ["static","table",name]}}
      return (state.1.includeTable (expansion.elim d (locateDeclaration · d)),state.2)
    if Surface.Frame.ColumnTypes.starts r.slice then
      let .ok types := Surface.Frame.ColumnTypes.read ⟨r.number,words,file,1⟩ | return state
      return (state.1,types)
    let head := (nominalHeader words).2
    let (_,_,kind :: raw :: _) := recordModifiers head | return state
    let name := qualify (raw.splitOn "<").head!
    if kind == "variant" then
      let text := r.slice.str.extract r.slice.startPos ⟨(Rows.endIndented r.slice.str r.after).byte⟩
      let .ok d := Headers.indentedProduct file text r.number none (indexOnly := true) | return state
      return (state.1.includeVariant d.header qualify,state.2)
    unless kind == "codes" do return state
    let .ok (_,raw) := Headers.codeDeclaration r.slice.str r.toRow.after ⟨r.number,catalogWords r.slice,file,1⟩ | return state
    let header : Line := ⟨r.number,["codes",name],file,1⟩
    let body := Surface.Frame.ColumnTypes.annotate state.2 raw.body
    let d := {raw with header,body := Surface.Frame.CodeColumns.expandMembers body}
    let d := expansion.elim d (locateDeclaration · d)
    let .ok (updated,_) := Surface.Frame.CodeColumns.declare state.1 d types.bindings | return state
    return (updated,state.2)
  index.1

/-- Only lexical selections enter source lookup. Column cells use their
    defining file's private catalog by identity. -/
def FileNames.catalog (ns : FileNames) (index : Thunk Surface.Frame.Codes) (importsOnly := false) :
    Surface.Frame.Codes :=
  let group := fun n => if importsOnly && ns.own.codes.contains n then none else
    ns.codes[n]?.bind fun id => index.get.group? id
  let rows := fun n => if importsOnly && ns.own.tables.contains n then none else
    ns.tables[n]?.bind fun id => index.get.namedRows? id
  {indirect := if ns.codes.isEmpty then none else some group,
   inheritedRows? := rows, provider? := fun id => index.get.group? id,
   providerRows? := fun id => index.get.namedRows? id}

def readCatalog (file src : String) (ns : FileNames)
    (expansion : Option Surface.Frame.Expansion := none) : Surface.Frame.Codes :=
  if ns.own.codes.isEmpty && ns.own.tables.isEmpty then {} else
  let rows := Headers.declarations src
  (codeHeaders file rows.groups ns.types expansion).includeDirect (codeHeaders file rows.localCases ns.types expansion)

/-- Keep the authored text and the imported rows that produced its
    expansion together. An expansion error is reported by the header reader. -/
structure ExpandedSource where
  file : String
  source : String
  codes : Surface.Frame.Codes
  expansion : Thunk (Except String (Option Surface.Frame.Expansion))

def ExpandedSource.expansion? (s : ExpandedSource) := s.expansion.get.toOption.join

private def expand (file source : String) (families : Surface.Frame.TemplateScope)
    (codes : Surface.Frame.Codes) : ExpandedSource :=
  ⟨file,source,codes,Thunk.mk fun _ => expandFrame (some file) source families codes⟩

structure ExpandedFiles where
  files : Files
  sources : List ExpandedSource
  catalog : Thunk Surface.Frame.Codes
  issued : Std.HashMap String Issued

/-- Index generated siblings while publishing the inventory of the expansion. -/
private def issuedDeclarations (e : Surface.Frame.Expansion) (declared : LocalNames.Inventory) : Issued :=
  let add := fun (out : Issuers) (n,_,line) =>
    match (e.site? line).bind (·.owner? 1) with
    | some ⟨file,some i,_⟩ => out.insert n (file,i)
    | _ => out
  {nominal := declared.nominal.foldl add {}, codes := declared.codes.foldl add {},
   tables := declared.tables.foldl add {}}

private def declarations (row : Substring) :=
  Bodies.isNamespace row || projectedCollection row ||
    Surface.Frame.FamilyDirective.applies row || Surface.Frame.FamilyDirective.selection row

/-- Local directives read preceding declarations. A literal selector in
    an imported template uses its provider's source or packed bindings. -/
def Files.headerCatalog (files : Files) (index : Thunk Surface.Frame.Codes) (file : String) :=
  let codes := (files.names.getD file {}).catalog index true
  let names := files.names
  let packed := files.templateBindings
  {codes with declaration? := fun owner => if owner == file then none else
    names[owner]?.map FileNames.toFileExports <|> packed[owner]?}

/-- Files in one component see the same imported literals and earlier
    projections. Commit their generated names together before expanding
    dependent files. Each body reuses its original expansion. -/
def Files.expandHeaders (files : Files) (templates : String → Surface.Frame.TemplateScope)
    (external : Surface.Frame.Codes) (symbol : String → String → String) : Except String ExpandedFiles := do
  let pending := Std.HashMap.ofList (files.texts.filter fun (_,src) => Rows.any src declarations)
  let literal := Thunk.mk fun _ => files.texts.foldl (init := external) fun acc (file,src) =>
    acc.includeDirect (readCatalog file src (files.names.getD file {}))
  let mut index := literal
  let mut bound := files
  let mut prepared : Std.HashMap String ExpandedSource := {}
  let mut issued := {}
  unless pending.isEmpty do
    for component in files.importOrder do
      let mut changes := #[]
      for file in component do
        let some src := pending[file]? | continue
        let codes := bound.headerCatalog index file
        let input := expand file src (templates file) codes
        prepared := prepared.insert file input
        if let some e := input.expansion? then changes := changes.push (file,e)
      if changes.isEmpty then continue
      let mut own := bound.names.map fun _ names => names.own
      let mut published := bound.names.map fun _ names => names.published
      for (file,e) in changes do
        let data := LocalNames.inventory e.source
        issued := issued.insert file (issuedDeclarations e data)
        let (local_,public_) := bound.dataExports symbol file data
        own := own.insert file local_
        published := published.insert file public_
      bound ← bound.bindExports own published
      let names := bound.names
      index := index.map fun scope => changes.foldl (init := scope) fun acc (file,e) =>
        let data := readCatalog file e.source (names.getD file {}) e
        {acc with direct := acc.direct.insertMany data.direct, staticTables := acc.staticTables.insertMany data.staticTables}
  let sources := files.texts.map fun (file,src) =>
    match prepared[file]? with
    | some input => input
    | none => expand file src (templates file) (bound.headerCatalog index file)
  return ⟨bound,sources,index,issued⟩

def ExpandedFiles.codes (expanded : ExpandedFiles) (file : String) :=
  (expanded.files.names.getD file {}).catalog expanded.catalog

/-- An instance may use its own sibling types and catalogs. A separate
    template from the same provider still sees the provider's declarations. -/
def generatedBindings (issued : Issued) (own : FileExports)
    (declared? : String → Option FileExports) : Std.HashMap Nat FileExports :=
  let add := fun (sites : Issuers) (siblings : FileExports) (initial : Std.HashMap Nat FileExports) =>
    sites.fold (init := initial) fun out name (file,at_) =>
      match out[at_]? <|> declared? file with
      | none => out
      | some owner => out.insert at_ (owner.select siblings name name)
  let typed := add issued.nominal {nominals := own.nominals, inherent := own.inherent} {}
  add issued.tables {tables := own.tables} (add issued.codes {codes := own.codes} typed)

def ExpandedFiles.dimensions (expanded : ExpandedFiles) : Std.HashMap String Surface.Frame.TypeNames := Id.run do
  let mut result := {}
  for input in expanded.sources do
    let ns := expanded.files.names.getD input.file {}
    let catalog := Thunk.mk fun _ =>
      let codes := expanded.codes input.file
      input.expansion?.elim codes fun e =>
        let declaration? := input.codes.declaration?
        let issued := expanded.issued.getD input.file {}
        let instances := generatedBindings {issued with nominal := {}} ns.own declaration?
        Surface.Frame.CodeProjection.fragmentScope {codes with declaration?} e instances
    let names := Headers.dimensions (input.expansion?.elim input.source (·.source)) catalog ns.codes
    if !names.isEmpty then result := result.insert input.file names
  return result

end Vive.Source
