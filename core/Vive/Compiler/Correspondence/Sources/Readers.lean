-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Compiler.Correspondence.Sources.Frames
import Vive.Frontend
import Vive.Core.Check.Arguments
import Vive.Core.Requirements.Structural

/-! Bind a worker to the lexical frame or provider
    retained at its defining site. Files and packages use the same readers. -/
namespace Vive.Compiler.Correspondence
open Core

/-- Keep foreign leaves as external boundaries. Recover their worker
    identities and callback specializations from the defining source. -/
def Definitions.providers (names : Definitions) (modules : List Source.Module) :
    Result (Std.HashMap String Proc) := do
  unless modules.any (fun m => m.declarations.any (·.words.head? == some "extern")) do return {}
  let declared := modules.map fun m =>
    let declarations := m.declarations.filter fun d => ["extern","import"].contains (d.words.headD "")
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

/-- Find the linked identity of a template's private worker in the
    issuing file, even when the caller declares the same name. -/
def SourceLookup.resolve (lookup : SourceLookup) (names : Definitions)
    (doc : LogicalSource.Document) (name : String) : Option String :=
  if let some (worker,file) := Source.FileNames.privateTarget? doc.env.calls name then
    names.locals[(doc.snapshot.origin file,worker)]?
  else
    let key := doc.snapshot.names.symbol name
    match lookup with
    | .member caller => names.member caller key
    | .projected _ worker => worker.resolve key

def withProjection (index : Slices.Index) (q : CheckedProc)
    (read : Proc → SourceLookup → Result (Option Frame.Source)) : Result (Option Frame.Source) := do
  let some b := index[q.decl.name]? | read q.decl (.member (.of q.decl))
  let some orig := b.original? | return some {
    signature := default,body := default,slice? := some b,params := b.worker.params}
  return (← read orig (.projected q.decl.origin b)).map fun s => {s with slice? := some b}

/-- The first occurrence of a path owns its text, as in the file loader. -/
def indexDocuments (inputs : List (String × α)) (prepare : String → α → β) : Std.HashMap String (Thunk β) :=
  Analysis.Associations.indexBy Prod.fst (fun (file,text) => Thunk.mk fun _ => prepare file text) inputs

end Vive.Compiler.Correspondence
