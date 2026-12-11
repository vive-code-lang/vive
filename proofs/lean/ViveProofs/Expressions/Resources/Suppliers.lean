-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Input
import ViveProofs.Surface.Frontend
import Vive.Compiler.Correspondence.Lexical.Services.Bindings
import Vive.Compiler.Package.Workers

/-! Recover the explicitly supplied procedures under their declared
    instance spellings. Their frame interpretation comes from a replay
    of the same source documents, including ordinary native leaves.
    Value statements use the separate declaration interpreter. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

structure Labels where
  workers : Checked
  target : Link.Renaming

private def Declarations.symbol (d : Declarations) (origin : String) (inst : ProcInstance) :=
  if d.origin.any (· != origin) then Lexical.Services.serviceKey inst.spelling
  else
    let name := (Lexical.Services.unqualified inst).spelling
    d.key (if d.values.contains name then name else inst.spelling)

def Declarations.labels (d : Declarations) (g : Checked) (named : Selection.Names) : Labels :=
  let originals := Lexical.Services.originals named
  let names := g.procs.map fun q =>
    let n := q.decl.name
    (n,d.symbol q.decl.origin (originals.get n))
  let index : Vive.Compiler.Package.WorkerIndex := {names := Std.HashMap.ofList names}
  let deployed := Std.HashMap.ofList (names.map Prod.swap)
  ⟨index.rename g,fun k => deployed.getD k k⟩

def Text.prepare : Text → Result (Checked × Catalog)
  | .file d => do
    let files ← d.files
    let input ← Vive.Compiler.fromFiles files
    return (input,fileCatalog files input)
  | .client d => do
    let snap : Supplied.Snapshot := ⟨← d.library.files,d.client,d.documents⟩
    let i ← snap.compile
    let .client catalog := i.evidence | throw "missing library catalog"
    return (i.program,catalog)

structure Meaning where
  declarations : Declarations
  suppliers : Checked

def Meaning.program (m : Meaning) := m.declarations.program

def interpret (d : Declarations) (input : Checked × Catalog) (name : String) : Result Meaning := do
  let (g,catalog) := input
  let base := d.name name
  let id := d.origin.bind (fun o => (Definitions.index g).resolve o base)
  let source ← Surface.select g (Selection.standalone g) catalog (id.getD base)
  let env := d.labels source.whole.meaning source.named
  return ⟨d,env.workers⟩

def Text.interpreter (t : Text) (syntax_ : Result Declarations) : String → Result Meaning :=
  let frames := Thunk.mk fun _ => t.prepare
  fun n => do interpret (← syntax_) (← frames.get) n

def Text.read (t : Text) := t.interpreter t.declarations

theorem Text.authored (input : Text.read t root = .ok m) : t.program = .ok m.program := by
  obtain ⟨d,source,rest⟩ := Result.bind_ok input
  obtain ⟨⟨g,cat⟩,_,done⟩ := Result.bind_ok rest
  obtain ⟨_,_,out⟩ := Result.bind_ok done
  cases out
  simp [Text.program,source,Meaning.program,Except.map]

open Reference

def Meaning.supply (m : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  Lexical.Owned.Exact.replies m.program.contracts (Lexical.Owned.External m.suppliers policy oracle)

def Meaning.produces (m : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  Lexical.Owned.Exact.Produces m.program (m.supply policy oracle)

def Text.produces (t : Text) (policy : RunPolicy) (oracle : Provider.Oracle σ) (root : String)
    (args : Slots) (before : Memory) (host : σ) (ok : Bool) (values : Slots) (after_ : Memory) (last : σ) :=
  ∃ m, t.read root = .ok m ∧ m.produces policy oracle root args before host ok values after_ last

end ViveProofs.Expressions.Resources
