-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files

/-! Resolve named rows and dimensions before reading procedure headers.
    Files in one import cycle share literal rows and the earlier projections. -/
namespace Vive.Source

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

def Origins.lookup? (origins : Origins α) (paths : Thunk Reachable.Paths)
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

/-- Keep the authored text and the imported rows that produced its
    expansion together. An expansion error is reported by the header reader. -/
structure ExpandedSource where
  file : String
  source : String
  codes : Surface.Frame.Codes
  expansion : Thunk (Except String (Option Surface.Frame.Expansion))

def ExpandedSource.expansion? (s : ExpandedSource) := s.expansion.get.toOption.join

/-- Share each physical input's expansion between the dimension and header passes. -/
def Files.expansions (files : Files) (templates : String → Surface.Frame.TemplateScope)
    (imported : String → Surface.Frame.Codes) : List ExpandedSource :=
  files.texts.map fun (file,source) =>
    let codes := imported file
    let expansion := Thunk.mk fun _ => expandFrame (some file) source (templates file) codes
    {file,source,codes,expansion}

/-- Index only the code families named as dimensions. Ordinary signatures
    can then use the same lexical type bindings as imported constructors. -/
def Files.dimensions (files : Files) (sources : List ExpandedSource)
    (external : Surface.Frame.Codes := {}) : Std.HashMap String Surface.Frame.TypeNames := Id.run do
  let mut providers := #[]
  let mut requests := #[]
  let mut families : Std.HashSet String := {}
  for input in sources do
    let dims := Headers.dimensions input.source fun _ => input.expansion?.map (·.source)
    if !dims.groups.isEmpty || (files.declaredModule? input.file).isSome then
      providers := providers.push (input,dims.groups)
    if dims.counts.isEmpty then continue
    for ts in dims.counts do
      families := Surface.Frame.Dimension.families ts families (fun n => dims.owned.names.getD n n)
    requests := requests.push (input.file,dims)
  if requests.isEmpty then return {}
  let mut index : DeclarationIndex := {}
  for (input,rows) in providers do
    let mut groups := rows
    if rows.any (fun r => staticCodes r.slice && (lineTokens r.slice)[2]?.any (families.contains ∘ r.qualify)) then
      if let some e := input.expansion? then groups := Headers.groups e.source
    index := index.add input.file (files.earlyProvider input.file groups families.contains)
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

end Vive.Source
