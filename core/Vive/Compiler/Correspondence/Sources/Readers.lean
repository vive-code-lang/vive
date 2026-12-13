-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Compiler.Correspondence.Sources.Frames
import Vive.Compiler.Correspondence.Values.Lowering
import Vive.Frontend
import Vive.Surface.Pipeline.Model
import Vive.Core.Check.Arguments
import Vive.Core.Requirements.Structural

/-! Bind a worker to the lexical frame, value declaration or provider
    retained at its defining site. Files and packages use the same readers. -/
namespace Vive.Compiler.Correspondence
open Core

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
def Catalog.frameLayouts (p : Checked) (tables : Tables.Pool) (modules : List Source.Module) : Result Layouts := do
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

abbrev ValueSources.Table := Std.HashMap String Expression.Source

/-- A function-valued lookup lets Lean rebuild both tables for each
    worker. Keep the tables in the per-module thunk instead. -/
structure ValueSources where
  declarations : ValueSources.Table
  adapters : Thunk ValueSources.Table

def ValueSources.lookup (sources : ValueSources) (name : String) :=
  sources.declarations[name]?.orElse fun _ => sources.adapters.get[name]?

/-- Derive generated span and task adapters from their owning source, only
    when a queried worker is absent from the authored declaration table. -/
private def deriveAdapters (values : ValueSources.Table) : ValueSources.Table := Id.run do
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
  let mut result : ValueSources.Table := {}
  for f in m.functions do
    unless f.decl.value matches .function {body := .statements _,..} do continue
    let n := f.decl.name.text
    if let some key := names[n]? then
      result := result.insert key {
        types := m.types,fn := f,names,templates,layouts,resolve
        providers := front.providers,operands := front.operandTemps n}
  return result

def ValueSources.of (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : ValueSources :=
  let result := valueDeclarations front layouts resolve
  ⟨result, deferredIndex fun _ => deriveAdapters result⟩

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
  let values := ValueSources.of ⟨#[],checked,{},{}⟩ layouts resolve
  return (values.lookup target.name).map fun s =>
    Authored.value {s with expansion := captured.expansion}

/-- An external worker has a declared ABI but no Surface body. Resolve
    its name against the captured declaration, including vtable members. -/
def Catalog.declaredProvider (layouts : Thunk (Result Layouts)) (names : Definitions) (p : Checked)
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

/-- The first occurrence of a path owns its text, as in the file loader. -/
def indexDocuments (inputs : List (String × α)) (prepare : String → α → β) : Std.HashMap String (Thunk β) :=
  Analysis.Associations.indexBy Prod.fst (fun (file,text) => Thunk.mk fun _ => prepare file text) inputs

end Vive.Compiler.Correspondence
