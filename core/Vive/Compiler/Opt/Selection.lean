-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Compiler.SiteSelector
import Vive.Core.KeyLower

namespace Vive.Compiler.Opt
open Core

/-- The reachable instances and the selected worker are independent of
    which optimizer passes run. Both sides of a comparison use this graph. -/
structure Selection where
  graph : Checked
  root : String
  worker : String
  instances : List (String × String)

/-- Concrete names and bodies belong to one root of one checked program.
    A frame edit that changes the program gets its own specialization. -/
structure Root where
  program : Checked
  name : String
  concrete : Thunk (Result NamedGraph) :=
    Thunk.mk fun _ => program.reachableNamed name

/-- Resolve a concrete symbol to its linked declaration and type arguments.
    Generated key helpers need not have a declaration in the input. -/
def Root.origins (entry : Root) (names : List (ProcInstance × String)) :
    Analysis.NameIndex (Option ProcInstance) :=
  let linked := Analysis.Associations.indexBy Prod.snd Prod.fst names
  let originals := entry.program.proceduresByName
  ⟨fun n => linked[n]? <|> originals[n]?.map fun _ => ⟨n,[]⟩⟩

def matchesInstance (name : String) (i : ProcInstance) :=
  i.name == name || i.spelling == name

/-- Imported declarations can have both a module-local spelling and
    a distinct linked name, even when no generic worker was generated. -/
private def Root.authored (entry : Root) (graph : Checked) (names : List (ProcInstance × String))
    (name : String) : List (ProcInstance × String) :=
  let origin := entry.origins names
  graph.procs.filterMap fun q => do
    let i ← origin.get q.decl.name
    let source := {i with name := q.decl.sourceName}
    guard (matchesInstance name source)
    return (source,q.decl.name)

def Root.select (entry : Root) (worker : Option String := none) : Result Selection := do
  let root := entry.name
  let (graph,names) ← entry.concrete.get
  let name := worker.getD root
  let resolved ← if (graph.findProc? name).isSome then pure name else
    let linked := names.filter fun (i,_) => matchesInstance name i
    match (if linked.isEmpty then entry.authored graph names name else linked) with
    | [(_,symbol)] => pure symbol
    | [] => pure name
    | hits =>
      let choices := hits.map fun (i,symbol) => s!"{i.spelling} ({symbol})"
      throw ("ambiguous instance: " ++ String.intercalate ", " choices)
  return ⟨graph,root,resolved,names.map fun (i,n) => (i.spelling,n)⟩

/-- A saved block can also match by its edited text, independently of
    the checked source instruction that supplied its template. -/
def selectSites (origin sel : String) (size : Nat) (lineAt : Nat → Option Line)
    (edited : Nat → Option String := fun _ => none) : List Nat :=
  match SiteSelector.parse? origin sel with
  | some address => address.pcs size lineAt
  | none =>
    let contains := fun (s : String) => (s.splitOn sel).length > 1
    (List.range size).filter fun pc => (edited pc).any contains || (lineAt pc).any fun line =>
      line.location == sel || contains (String.intercalate " " line.words)

def matchingPCs (p : CheckedProc) (sel : String) : List Nat :=
  selectSites p.decl.origin sel p.code.size (p.decl.body[·]?)

def selected (p : CheckedProc) (site : Option String) : Result (Option (List Nat)) := do
  let some sel := site | return none
  let pcs := matchingPCs p sel
  if pcs.isEmpty then throw s!"no instruction matches {sel} in {p.decl.name}"
  return some pcs

end Vive.Compiler.Opt
