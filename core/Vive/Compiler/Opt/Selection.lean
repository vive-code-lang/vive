-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def matchesSource (p : CheckedProc) (sel : String) (pc : Nat) :=
  (p.decl.body[pc]?).any fun line => line.location == sel || ((String.intercalate " " line.words).splitOn sel).length > 1

/-- Decimal selectors address the current graph directly. Other selectors
    match source locations or instruction fragments in graph order. -/
def selectSites (size : Nat) (sel : String) (bySource : Nat → Bool) : List Nat :=
  if let some pc := sel.toNat? then if pc < size then [pc] else []
  else (List.range size).filter bySource

def selected (p : CheckedProc) (site : Option String) : Result (Option (List Nat)) := do
  let some sel := site | return none
  let pcs := selectSites p.code.size sel (matchesSource p sel)
  if pcs.isEmpty then throw s!"no instruction matches {sel} in {p.decl.name}"
  return some pcs

end Vive.Compiler.Opt
