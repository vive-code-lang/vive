-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Source.Module.Files
import Vive.Source.Module.Frame
import Vive.Source.Module.Index

/-! Resolve named rows and dimensions before reading procedure headers.
    Files in one import cycle share literal rows and the earlier projections. -/
namespace Vive.Source

/-- Collect named rows before generating declarations. Headers.groups and
    Headers.dimensions supply only visible rows from declaration sections. -/
def codeHeaders (file : String) (rows : Array Headers.HeaderRow) (needed : String → Bool)
    (expansion : Option Surface.Frame.Expansion := none) : Surface.Frame.Codes :=
  let initial : Surface.Frame.Codes × Surface.Frame.ColumnTypes := ({},{})
  let index := rows.foldl (init := initial) fun state r => Id.run do
    let words := lineTokens r.slice
    if staticTable r.slice && !generatedTable r.slice then
      let text := r.slice.str.extract r.slice.startPos ⟨(Rows.endIndented r.slice.str r.after).byte⟩
      let .ok d := Surface.Frame.LiteralTable.read file text r.number | return state
      return (state.1.includeTable (expansion.elim d (locateDeclaration · d)),state.2)
    if Surface.Frame.ColumnTypes.starts r.slice then
      let .ok types := Surface.Frame.ColumnTypes.read ⟨r.number,words,file,1⟩ | return state
      return (state.1,types)
    let head := (nominalHeader words).2
    let (_,_,kind :: raw :: _) := recordModifiers head | return state
    let name := r.qualify (raw.splitOn "<").head!
    unless needed name do return state
    if kind == "variant" then
      let text := r.slice.str.extract r.slice.startPos ⟨(Rows.endIndented r.slice.str r.after).byte⟩
      let .ok d := Headers.indentedProduct file text r.number none | return state
      return (state.1.includeVariant d.header r.qualify,state.2)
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

/-- Index the providers for early declaration lookup on authored
    names and body lookup after expansion. Parsed modules supply their
    published names without reading the source text. -/
@[specialize] def Files.nominalIndex (files : Files) (sources : List α)
    (fileOf text : α → String) : NominalIndex := Id.run do
  let mut index : NominalIndex := {}
  for input in sources do
    let file := fileOf input
    let names := files.typeInventory file (Thunk.mk fun _ => text input)
    for n in names.nominal do index := index.insert n (file :: index.getD n [])
  return index

def Files.importCodes (files : Files) (external : Surface.Frame.Codes) (file : String)
    (literal : Thunk DeclarationIndex) (earlier : Thunk Projections) : Surface.Frame.Codes :=
  let paths := Thunk.mk fun _ => (importsFor files.dependencies file).erase file
  let scope := literal.map fun providers =>
    (FrameInterface.importProviders {} (files.dependencies.getD file []) providers.headers providers.origins paths.get).codes
  {indirect := some (DeclarationIndex.lookup? scope external earlier paths)
   nominal? := fun n => external.nominal? n <|> literal.get.nominals.get.lookup? paths.get.contains n <|>
     earlier.get.nominal? paths.get n
   inheritedRows? := fun n =>
     let imported := Surface.Frame.NamedRows.merge? (literal.get.rows.lookup? paths.get n) (earlier.get.lookupRows? paths.get n)
     Surface.Frame.NamedRows.merge? imported (external.namedRows? n)}

def projectedCodes (file src : String) (families : Surface.Frame.TemplateScope)
    (codes : Surface.Frame.Codes) : Surface.Frame.Codes :=
  match expandFrame file src families codes with
  | .ok (some e) =>
    let groups := codeHeaders file (Headers.groups e.source) (fun _ => true) (some e)
    let nominal := Core.deferredIndex fun _ =>
      Std.HashSet.ofArray (LocalNames.inventory e.source (Comments.hidden e.source)).nominal
    {groups with nominal? := fun n => if nominal.get.contains n then some n else none}
  | _ => {}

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
  let nominals := Thunk.mk fun _ => files.nominalIndex files.texts Prod.fst Prod.snd
  let seed : DeclarationIndex × Std.HashMap String (String × List Collection) := ({nominals},{})
  let (literal,pending) := files.texts.foldl (init:=seed) fun (index,pending) (file,src) =>
    let declared := Headers.declarations src
    let rows := declared.groups
    let names := if declared.generates then [Collection.generated] else rows.toList.filterMap fun row =>
      if !projectedCollection row.slice then none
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

def Files.expandedNominals (files : Files) (sources : List ExpandedSource) : Thunk NominalIndex :=
  Thunk.mk fun _ => files.nominalIndex sources ExpandedSource.file
    (fun input => input.expansion?.elim input.source (·.source))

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
    (external : Surface.Frame.Codes := {}) (nominals := files.expandedNominals sources) :
    Std.HashMap String Surface.Frame.TypeNames := Id.run do
  let mut providers := #[]
  let mut requests := #[]
  let mut families : Std.HashSet String := {}
  for input in sources do
    let dims := Headers.dimensions input.source fun _ => input.expansion?.map (·.source)
    if !dims.groups.isEmpty || (files.declaredModule? input.file).isSome then
      providers := providers.push (input,dims.groups)
    if dims.counts.isEmpty then continue
    let requested := dims.counts.foldl (fun names ts => Surface.Frame.Dimension.families ts names) {}
    for n in requested do
      families := families.insert n
      if let some key := dims.types.bindings[n]? then families := families.insert key
      else for stem in dims.types.prefixes do families := families.insert (stem ++ n)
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
    let paths := importsFor files.dependencies file
    let env := FrameInterface.importProviders {} (files.dependencies.getD file []) index.headers index.origins paths
    let imported := env.codes.includeDirect (index.headers.getD file {}).codes
    let own := codeHeaders file dims.localCases families.contains
    let lookup := fun n => imported.group? n <|> external.group? n
    let raw := {own with indirect := some lookup}
    let provider? := fun n => external.nominal? n <|> nominals.get.lookup? paths.contains n
    let codes := Surface.Frame.Logical.CodeScope.withTypes (raw.inOwner dims.owned.names) {dims.types with provider?}
    let names := dims.counts.foldl (Surface.Frame.Dimension.bind codes) {}
    result := result.insert file names
  return result

end Vive.Source
