-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def Selection.resolve (source : Checked) (root : String) (worker : Option String := none) : Result Selection := do
  let (graph,names) ← source.reachableNamed root
  let name := worker.getD root
  let resolved ← if (graph.findProc? name).isSome then pure name else
    match names.filter (fun (i,_) => i.spelling == name || i.name == name) with
    | [(_,symbol)] => pure symbol
    | [] => pure name
    | hits => throw ("ambiguous instance: " ++ String.intercalate ", " (hits.map fun (i,_) => i.spelling))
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
