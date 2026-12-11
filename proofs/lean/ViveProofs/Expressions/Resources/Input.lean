-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Documents
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Verifier
import Vive.Compiler.Correspondence.Lexical.Services.FrameType

/-! Resolve resource-bearing bodies from the authored documents.
    The declaration table contains source statements, the external
    formal roles and the nominal storage declarations. Internal
    source names are distinct from imported service instances. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

inductive Text where
  | file (sources : Documents)
  | client (sources : Clients.Text)

abbrev Bodies := Std.HashMap String Expression.Source

structure Declarations where
  values : Bodies
  scope : Program
  origin : Option String

private def carriers (types : Vive.Surface.TypeEnv) (modules : List Vive.Source.Module) : Result (List Record) := do
  let source : Vive.Source.Module := {file := none,declarations := Vive.Surface.Ownership.declarations types}
  let (all,_) ← Vive.Frontend.packageDeclarations [source] modules
  return all.program.records

private def authored (s : Clients.Sources) (records : List Record) : Result Declarations := do
  let (layouts,_) ← s.client.physical s.direct
  let table := valueDeclarations s.client.toPipeline layouts some
  return ⟨table,{s.library.scope with records},some s.client.graph.modules[0]!.path⟩

private def embedded (d : Documents) : Result Declarations := do
  let files ← d.files
  let scope := (← Vive.Frontend.declarations (← files.modules)).program
  let names ← ProcedureScope.bind scope.procs
  let skeleton : Checked := {records := scope.records,procs := names.procs.map fun decl => {decl,graph := default}}
  let catalog := fileCatalog files skeleton
  let mut table := {}
  for decl in names.procs do
    if let .ok (some (.value body)) := catalog decl.name then
      if body.adapter?.isNone then table := table.insert decl.name body
  return ⟨table,{scope with procs := names.procs},none⟩

def Text.declarations : Text → Result Declarations
  | .client t => do
    let src ← t.read
    let modules ← (← t.library.files).modules
    authored src (← carriers src.client.checked.types modules)
  | .file t => do
    if t.texts.head?.any (Vive.Source.hasEmbedded ∘ Prod.snd) then return ← embedded t
    let src ← Clients.standalone t
    authored src src.library.scope.records

open Lexical.Services (serviceKey serviceName?)

def Declarations.key (d : Declarations) (name : String) :=
  (d.values[name]?).elim (serviceKey name) (·.fn.decl.name.text)

def Declarations.prepare (d : Declarations) (c : Expression.Source) : Expression.Source :=
  {c with names := c.names.map fun _ n => d.key n
          resolve := fun n => some (d.key ((c.resolve n).getD n))}

def Declarations.entries (d : Declarations) :=
  d.values.toList.map fun (n,c) => (c.fn.decl.name.text,(n,d.prepare c))

def Declarations.name (d : Declarations) (logical : String) :=
  ((d.values.toList.find? (fun (_,c) => c.fn.decl.name.text == logical)).map Prod.fst).getD logical

def Declarations.program (d : Declarations) :=
  let table := Std.HashMap.ofList d.entries
  let declared : Lexical.Owned.Program := ⟨fun key => (table[key]?).map Prod.snd,d.scope.records⟩
  let providers := Std.HashMap.ofList (d.scope.procs.map fun f => (f.name,f))
  let find := fun k => do
    let spec ← serviceName? k
    providers[(spec.splitOn "<").head!]?
  Lexical.Owned.Exact.declared declared find

def Text.program (text : Text) := text.declarations.map Declarations.program

end ViveProofs.Expressions.Resources
