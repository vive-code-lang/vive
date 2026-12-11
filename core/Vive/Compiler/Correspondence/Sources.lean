-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Frames
import Vive.Compiler.Correspondence.Values.Lowering
import Vive.Compiler.Package.Load
import Vive.Core.Check.Arguments
import Vive.Core.Requirements.Structural

/-! Restore source catalogs from file closures, bound providers and
    package units. Recovered names keep their defining file and layout. -/
namespace Vive.Compiler.Correspondence
open Core

open Catalog (missing)

/-- Keep foreign leaves as external boundaries. Recover their worker
    identities and callback specializations from the defining source. -/
def Definitions.providers (names : Definitions) (modules : List Source.Module) :
    Result (Std.HashMap String Proc) := do
  unless modules.any (fun m => m.declarations.any (·.words.head? == some "foreign")) do return {}
  let declared := modules.map fun m =>
    let declarations := m.declarations.filter fun d => ["foreign","import"].contains (d.words.headD "")
    {m with declarations}
  let (source,_) ← Frontend.packageDeclarations declared modules
  let mut table := {}
  for d in source.program.procs do
    if let some key := names.resolve d.origin d.name then
      table := table.insert key {d with name := key}
  return table

def Definitions.callback (names : Definitions) (p : Checked) (d : Proc) : Result (Option (String × List Ty)) := do
  let some (n,ts) := d.callback | return none
  let some key := names.resolve d.origin n | throw s!"unknown lexical callback '{n}'"
  let target := (← p.procedure key).decl
  let ts ← if !ts.isEmpty || target.params.isEmpty then pure ts else do
    let some actual := d.args.head? | throw "missing callback context"
    let some formal := target.args.head? | throw "missing callback receiver"
    Check.inferredCallTypes key target.params (← Check.inferCallBinding key [] formal.ty actual.ty)
  return some <| (p.methods.target? key ts).elim (key,ts) (fun target => (target,[]))

/-- Group members with no advertised type collect evidence across the
    source call graph. Keep the schemas to expand explicit argument cuts. -/
private def frameLayouts (p : Checked) (tables : Tables.Pool) (modules : List Source.Module) : Result Layouts := do
  let schemas := modules.filterMap fun m =>
    let declarations := m.declarations.filter (·.words.head? == some "frame")
    if declarations.isEmpty then none else some {m with declarations}
  let mut bindings := {}
  let mut families := []
  let mut fields := []
  let mut hosts := []
  let mut aliases := []
  let mut variants := {}
  for m in ← Frontend.Layouts.resolve modules do
    let file := m.file.getD ""
    let owned := m.declarations.toList.filterMap fun d =>
      if d.isPrivate && d.words.head? == some "variant" then some d.words else none
    variants := variants.insert file owned
    for d in m.declarations do
      match d.words with
      | "bytefields" :: _ => fields := (← ByteFields.parse d.words) :: fields
      | "host" :: n :: _ => hosts := n :: hosts
      | "type" :: _ => aliases := (← parseAlias d.header.location d.words) :: aliases
      | _ => pure ()
      if let some f := d.procedure then
        bindings := bindings.insert (file,f.name) f.frame
        if f.name.contains ':' then
          let sig ← declaredProc f.name
          if sig.floatFamily then
            if let some (name,_) := (tables.names.resolve file sig.name).bind floatInstance? then
              families := (name,file,d.header.location,f) :: families
  let scope := Thunk.mk fun _ => TypeScope.prepare aliases (p.records.map fun r => (r.name,r.params.length)) hosts
  let types := if hosts.isEmpty then none else some scope
  let headers ← families.mapM fun (name,file,loc,f) => do
    let d ← Frontend.Header.read (← scope.get).resolve [] loc file f.name true f.frame
    return {d with name}
  return {
    schemas,literals := tables.declarations,bindings,fields,types,privateVariants := variants
    providers := Thunk.mk fun _ => tables.names.providers modules
    families := headers}

private abbrev ValueTable := Std.HashMap String Expression.Source

/-- A function-valued lookup lets Lean rebuild both tables for each
    worker. Keep the tables in the per-module thunk instead. -/
private structure ValueSources where
  declarations : ValueTable
  adapters : Thunk ValueTable

private def ValueSources.lookup (sources : ValueSources) (name : String) :=
  sources.declarations[name]?.orElse fun _ => sources.adapters.get[name]?

/-- Derive generated span and task adapters from their owning source, only
    when a queried worker is absent from the authored declaration table. -/
private def adapters (values : ValueTable) : ValueTable := Id.run do
  let mut result := {}
  for (_,c) in values do
    let .ok (_,body) := Values.lower c | continue
    for (d,index) in body.helpers.zipIdx do
      let some key := d.procedure.bind (fun p => c.resolve p.name) | continue
      result := result.insert key {c with adapter? := some index}
  return result

/-- Reuse the source layout planner's exact worker symbols. Several closed
    instances may have the same authored name and source location. -/
def valueDeclarations (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : Std.HashMap String Expression.Source := Id.run do
  let m := front.checked
  let mut names := {}
  for (n,plan) in layouts do
    if let some key := resolve plan.name then names := names.insert n key
  let templates := m.instances
  let mut result : ValueTable := {}
  for f in m.functions do
    unless f.decl.value matches .function {body := .statements _,..} do continue
    let n := f.decl.name.text
    if let some key := names[n]? then
      result := result.insert key {
        types := m.types,fn := f,names,templates,layouts,resolve
        providers := front.providers,operands := front.operandTemps n}
  return result

private def valueSources (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : ValueSources :=
  let result := valueDeclarations front layouts resolve
  ⟨result, deferredIndex fun _ => adapters result⟩

/-- A physical declaration can enclose either Surface language. Ask
    the source loader for the block before it emits any instructions. -/
def directSource (doc : LogicalSource.Document) (target : Proc)
    (resolve : String → Option String) : Result (Option Authored) := do
  if let some body ← LogicalSource.find doc target resolve then return some body
  let captured := doc.snapshot
  unless Source.hasEmbedded captured.text do return none
  let file := doc.file
  let env := doc.env
  let (unit,blocks) ← Source.embeddedBodies captured.text file env
  let imports := unit.imports.filterMap fun i => (Vive.Std.Library.resolve i).toOption
  let entries : FrameEntries := blocks.frames.map fun (d,tokens,shapes) => do
    let p := d.procedure.get!
    let sig ← declaredProc p.name
    let tokens := Surface.Frame.Logical.privateTokens captured.sites tokens
    let source : Frame.Source := {
      signature := p.frame,body := {tokens},params := sig.params
      expansion := captured.expansion
      declaration := d,types := captured.names.types,environment := {env with shapes},imports}
    return (sig,source)
  if let some body ← (chooseFrame doc.schemas file entries resolve).read target then return some body
  if blocks.values.isEmpty then return none
  let bodies ← Surface.mapFramedValues file unit.declarations blocks.values env.calls
    fun _ types fn _ layouts => pure (types,fn,layouts)
  let some (types,_,layouts) := bodies[0]? | return none
  let checked : Surface.CheckedModule := {types,functions := bodies.map (·.2.1)}
  let values := valueSources ⟨#[],checked,{},{}⟩ layouts resolve
  return (values.lookup target.name).map fun s =>
    Authored.value {s with expansion := captured.expansion}

private def moduleSources (files : Source.Files) (names : Definitions) (file : String) : Result ValueSources := do
  let some snapshot := files.surfaceCaptures[file]? | missing
  let docs := files.lexicalTexts.insertMany files.texts
  let f ← files.admitValues (← Surface.ModuleGraph.restore snapshot docs)
  let scope := files.names.getD file {}
  let (layouts,_) ← f.physical
  return valueSources f.toPipeline layouts (names.resolve file ∘ scope.symbol)

private def mixedSources (files : Source.Files) (names : Definitions) (file : String) : Result ValueSources := do
  let (_,_,front) ← match files.surfaceCaptures[file]? with
    | some c => Source.frameGraph (← Surface.ModuleGraph.restore c (files.lexicalTexts.insertMany files.texts))
    | none =>
      let some text := files.texts.lookup file | missing
      Source.frameWithValues file text (some file)
  let some front := front | missing
  let scope := files.names.getD file {}
  let (_,targets) := Source.valueCalls front.graph
  let (layouts,_) ← front.physical targets
  return valueSources front.toPipeline layouts (names.resolve file ∘ scope.symbol)

/-- An external worker has a declared ABI but no Surface body. Resolve
    its name against the captured declaration, including vtable members. -/
private def declaredProvider (layouts : Thunk (Result Layouts)) (names : Definitions) (p : Checked)
    (q : CheckedProc) : Result Bool := do
  let some d := (← (← layouts.get).providers.get)[q.decl.name]? | do
    if q.decl.nativeLeaf matches some (.external _) | some (.indirect _) then
      throw s!"missing declaration for foreign worker '{q.decl.sourceName}'"
    return false
  let d := {d with callback := ← names.callback p d}
  if Selection.SameContract d q.decl then return true
  throw s!"provider declaration differs at '{q.decl.sourceName}'"

inductive SourceLookup where
  | member (caller : Definitions.Caller)
  | projected (origin : String) (worker : Slices.Projection)

def SourceLookup.origin : SourceLookup → String
  | .member caller => caller.origin
  | .projected file _ => file

def SourceLookup.resolve (names : Definitions) : SourceLookup → String → Option String
  | .member caller => names.member caller
  | .projected _ worker => worker.resolve

structure Readers where
  get : SourceLookup → WorkerReader

abbrev Readers.of {α : Type} (_members : List α) (_decl : α → Proc)
    (read : SourceLookup → WorkerReader) : Readers := ⟨read⟩

/-- Share the reader only between workers with the same lexical
    bindings. A projection uses its original resolver. -/
private def Readers.indexed {α : Type} (members : List α) (decl : α → Proc)
    (read : SourceLookup → WorkerReader) : {rs : Readers // rs.get = read} :=
  let cell := fun lookup => {v : WorkerReader // v = read lookup}
  let table := deferredIndex fun _ => members.foldl
    (init := ({} : Std.DHashMap Definitions.Caller fun site => Thunk (cell (.member site)))) fun acc member =>
      let site := Definitions.Caller.of (decl member)
      if acc.contains site then acc else
        acc.insert site (Thunk.mk fun _ => ⟨read (.member site),rfl⟩)
  let find : (lookup : SourceLookup) → cell lookup := fun
    | .member site => match table.get.get? site with
      | some entry => entry.get
      | none => ⟨read (.member site),rfl⟩
    | .projected file p => ⟨read (.projected file p),rfl⟩
  ⟨⟨fun site => (find site).val⟩,funext fun site => (find site).property⟩

private def Readers.shared {α : Type} (members : List α) (decl : α → Proc) (read : SourceLookup → WorkerReader) :=
  (Readers.indexed members decl read).val

@[csimp] private theorem Readers.of_eq : @Readers.of = @Readers.shared := by
  funext α members decl read
  exact congrArg Readers.mk (Readers.indexed members decl read).property.symm

def withProjection (index : Slices.Index) (q : CheckedProc)
    (read : Proc → SourceLookup → Result (Option Authored)) : Result (Option Authored) := do
  let some b := index[q.decl.name]? | read q.decl (.member (.of q.decl))
  let some orig := b.original? | return some (.framed {
    signature := default,body := {tokens := #[]},slice? := some b,params := b.worker.params})
  match ← read orig (.projected q.decl.origin b) with
  | some (.framed s) => return some (.framed {s with slice? := some b})
  | none => return none
  | _ => throw "expected a framed slice worker"

def fileTables (files : Source.Files) (p : Checked) : Tables.Pool :=
  {names := Definitions.index p, modules := Thunk.mk fun _ => files.modules}

/-- The first occurrence of a path owns its text, as in the file loader. -/
def indexDocuments (inputs : List (String × α)) (prepare : String → α → β) : Std.HashMap String (Thunk β) :=
  Analysis.Associations.indexBy Prod.fst (fun (file,text) => Thunk.mk fun _ => prepare file text) inputs

/-- Restore captured lexical source once per queried module. -/
def fileCatalog (files : Source.Files) (p : Checked) : Catalog :=
  let tables := fileTables files p
  let names := tables.names
  let modules := tables.modules
  let layouts := Thunk.mk fun _ => modules.get.bind (frameLayouts p tables)
  let children := deferredIndex fun _ => do
    if !p.procs.any (fun q => !q.decl.childWindows.isEmpty) then return {}
    Slices.index (← Frontend.declarations (← modules.get)).program
  let values := files.surfaceModules.map fun file _ => Thunk.mk fun _ => moduleSources files names file
  let pending := indexDocuments files.frames.toList fun file unit =>
    let imports := files.frameImports.getD file {}
    let env := (Source.FrameInterface.ofModule unit.unit).map imports.includeProvider
    let values := Thunk.mk fun _ => mixedSources files names file
    let entries := FrameEntries.of unit
    let scope := files.names.getD file {}
    let readers := env.map fun e =>
      Readers.of (p.procs.filter (·.decl.origin == file)) (·.decl) fun lookup =>
        frameSource layouts e entries file scope.types (lookup.resolve names ∘ scope.symbol)
    (readers,values)
  let docs := indexDocuments files.texts fun file text =>
    let prepared := files.preparedFrames.getD file {}
    if prepared.headers.isEmpty && !Source.hasEmbedded text then none else
      let imports := files.frameImports.getD file {}
      let snapshot := Surface.Package.FramedText.ofFile text prepared (files.names.getD file {}) imports.tables
      some (LogicalSource.prepare layouts (imports.includeProvider prepared.localScope) file snapshot)
  Catalog.ofProgram p (tables := tables) fun proc => do
    if ← declaredProvider layouts names p proc then return none
    if Frame.providerForwarder p proc then return none
    withProjection (← children.get) proc fun target lookup => do
      let origin := lookup.origin
      if let some module := values[origin]? then
        let some c := (← module.get).lookup target.name | missing
        return some (.value c)
      if let some doc := pending[origin]? then
        let (readers,module) := doc.get
        if let some source ← ((← readers).get lookup).read target then return some source
        let some c := (← module.get).lookup target.name | missing
        return some (.value c)
      let some doc := docs[origin]?.bind Thunk.get | return none
      directSource doc target (lookup.resolve names ∘ (files.names.getD origin {}).symbol)

/-- Keep the client's admitted lexical types and provider call plans.
    Workers from the library still use their own defining files. -/
def clientCatalog (files : Source.Files) (front : Surface.Frontend) (p : Checked) : Result Catalog := do
  let origin := front.graph.modules[0]!.path
  let resolve := (Definitions.index p).resolve origin
  let (layouts,_) ← front.physical
  let values := valueSources front.toPipeline layouts resolve
  let provider := fileCatalog files p
  return Catalog.ofProgram p (tables := provider.tables) fun q => do
    if q.decl.origin != origin then return ← provider q.decl.name
    if let some units := front.operations then
      let u ← units.member q.decl.sourceName
      let d ← Frame.operation u origin
      return some (.framed {signature := d.procedure.get!.frame,body := {tokens := #[]},
                            declaration := d,operation? := some u,resolve})
    let some c := values.lookup q.decl.name | missing
    return some (.value c)

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

private def packageValues (index : Surface.Package.SourceIndex) (resolve : String → Option String) :=
  let checked : Surface.CheckedModule := {types := index.types,functions := index.functions}
  valueSources ⟨#[],checked,index.providers,index.ownership⟩ index.layouts resolve

def inModule (resolve : String → Option String) (ctx : Surface.Package.Names) (name : String) : Option String := do
  let target ← (ctx.resolve ((Surface.Site.atPosition 0 0).token name)).toOption
  resolve target.text

structure FrameInput where
  origin : String
  names : Surface.Package.Names
  environment : Source.FrameInterface
  entries : Thunk FrameEntries

/-- Keep file resolution errors at their place in the authored inventory. -/
def packageFrames (src : Surface.Package.Prepared) (index : Surface.Package.SourceIndex) : List (Result FrameInput) :=
  index.units.toList.filterMap fun file => do
    let unit ← file.framed
    let info ← src.infos.find? (·.disk == file.disk)
    return do
      let ctx ← info.names src.scope
      let origin := ctx.owner.package ++ "/" ++ file.disk
      return {origin,names := {ctx with privateNames := src.privateNames.getD file.disk {}},
              environment := src.lexical.getD origin {},entries := Thunk.mk fun _ => FrameEntries.of unit}

def packageReaders (names : Definitions) (layouts : Thunk (Result Layouts)) (a : Package.Admitted)
    (index : Surface.Package.SourceIndex) : Readers :=
  let inputs := Analysis.NameIndex.firstResult (some ∘ FrameInput.origin) (packageFrames a.sources index)
  Readers.of a.product.image.members (·.signature) fun lookup =>
    let resolve := lookup.resolve names
    let values := packageValues index resolve
    let framed := deferredIndex fun _ => (inputs.get lookup.origin).map fun unit? =>
      unit?.map fun unit =>
        frameSource layouts unit.environment unit.entries.get unit.origin unit.names.typeNames (inModule resolve unit.names)
    ⟨fun target => do
      if let some c := values.lookup target.name then return some (.value c)
      let some reader ← framed.get | return none
      let some body ← reader.read target | missing
      return some body⟩

structure PackageSources where
  admitted : Package.Admitted
  children : Thunk (Result Slices.Index)
  documents : Std.HashMap String (Thunk LogicalSource.Document)
  readers? : Option Readers

def packageSource (names : Definitions) (unit : PackageSources)
    (target : Proc) (lookup : SourceLookup) : Result (Option Authored) := do
  if let some doc := unit.documents[lookup.origin]? then
    let doc := doc.get
    let resolve := lookup.resolve names
    let key := doc.snapshot.owner?.elim resolve (inModule resolve)
    return ← directSource doc target (key ∘ doc.snapshot.names.symbol)
  let some readers := unit.readers? | return none
  (readers.get lookup).read target

private def packageSlices (a : Package.Admitted) : Result Slices.Index := do
  let some (identity,deps) := a.sliceImports? | return {}
  let imports ← Package.coalesce deps
  let (decls,_) ← Frontend.packageDeclarations a.modules imports.headers
  Slices.index decls.program (imports.members.map (·.signature)) imports.slices identity

def PackageSources.of (names : Definitions) (layouts : Thunk (Result Layouts)) (a : Package.Admitted) : PackageSources :=
  let docs := indexDocuments a.sources.direct.toList fun file =>
    LogicalSource.prepare layouts (a.sources.lexical.getD file {}) file
  ⟨a,Thunk.mk fun _ => packageSlices a,docs,a.sources.index?.map (packageReaders names layouts a)⟩

def packageCatalog (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Catalog :=
  let names := Definitions.index p
  let admitted := sources.flatMap (·.modules)
  let tables : Tables.Pool := {names,modules := Thunk.pure (.ok admitted)}
  let layouts := Thunk.mk fun _ => frameLayouts p tables <|
    admitted ++ (units.flatMap (·.headers)).filter fun m =>
      !sources.any (fun a => a.modules.any (·.file == m.file))
  let packages := sources.map (PackageSources.of names layouts)
  Catalog.ofProgram p (tables := tables) fun q => do
    let some unit := packages.find? (fun unit =>
      unit.admitted.product.image.members.any (·.signature.name == q.decl.name)) | return none
    if ← declaredProvider layouts names p q then return none
    if Frame.providerForwarder p q then return none
    withProjection (← unit.children.get) q (packageSource names unit)

def packageSources (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Sources :=
  (packageCatalog sources p units).retained

end Vive.Compiler.Correspondence
