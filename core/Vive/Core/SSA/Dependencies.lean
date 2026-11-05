-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

namespace Vive.Core.SSA

/-- Index demanded values and any operands supplied directly as frame places.
    Literals do not link unrelated definitions. -/
inductive Dependency where
  | value (v : Value)
  | place (p : Nat)
  deriving BEq, Hashable, Inhabited

private def name? (v : Value) : Option Dependency := match v with
  | .literal _ | .boolean _ | .vacant => none
  | v => some (.value v)

def dependencyAt (g : Graph) (pc home : Nat) : Option Dependency :=
  match g.valueAt? pc home with
  | some v => name? v
  | none => some (.place home)

private def source (site : Site) : Word → Option (Dependency × Nat)
  | .literal _ => none
  | .load p => some (.place p.index,p.index)
  | .use v => (name? v).map (·,site.homeOf v)

private def destination : Binding → Option (Dependency × Nat)
  | .place p => some (.place p.index,p.index)
  | .value i _ v _ => (v.bind name?).map (·,i)

structure Dependencies where
  homes : Std.HashMap Dependency (List Nat) := {}
  neighbors : Std.HashMap Dependency (List Dependency) := {}
  measured : List Dependency := []
  measuredHomes : List Nat := []

private def Dependencies.connect (s : Dependencies) (operands : List (Option (Dependency × Nat))) :=
  Id.run do
    let used := operands.reduceOption
    let mut homes := s.homes
    let mut neighbors := s.neighbors
    for (v,home) in used do
      homes := homes.alter v fun old => some ((old.getD []).insert home)
      for (other,_) in used do
        if other != v then neighbors := neighbors.alter v fun old => some ((old.getD []).insert other)
    return {s with homes, neighbors}

/-- Dependencies of word differences and guards. Multiple definitions of a
    source slot meet only through actual SSA arguments to the same block. -/
def Dependencies.build (g : Graph) (extents : Std.HashSet Nat) : Dependencies := Id.run do
  let mut graph : Dependencies := {}
  for p in g.parameters do
    let some home := p.value.home? | continue
    let out := some (Dependency.value p.value, home)
    for (_,input) in p.incoming do
      graph := graph.connect [out, (name? input).map (·,input.home?.getD home)]
  let observe := fun (state : Dependencies) (home : Nat) (v : Option (Dependency × Nat)) =>
    {(state.connect [v]) with measuredHomes := home :: state.measuredHomes
                              measured := v.elim state.measured fun x => x.1 :: state.measured}
  for site in g.sites do
    match site.instruction with
    | .step (.len d buf) .. =>
      if extents.contains buf.home then
        graph := observe graph d.home (destination d)
    | .step (.openWindow d _ _ count) .. =>
      if extents.contains d.home then
        if let some use := source site count then graph := observe graph use.2 (some use)
    | .step (.set d a) .. => graph := graph.connect [destination d,source site a]
    | .step (.bin .add d a b) .. | .step (.bin .sub d a b) .. =>
      graph := graph.connect [destination d,source site a,source site b]
    | .step (.cmp _ a b) .. => graph := graph.connect [source site a,source site b]
    | _ => pure ()
  return graph

/-- Return the allocated homes of the demanded values. The difference
    certificate then checks the actual frame transfers at the original PCs. -/
def Dependencies.slice (s : Dependencies) (roots : List Dependency) (homes : Std.HashSet Nat)
    (limit : Nat) : Option (Std.HashSet Nat) := Id.run do
  let mut words := homes
  let mut seen : Std.HashSet Dependency := {}
  let mut todo := s.measured ++ roots
  for i in s.measuredHomes do words := words.insert i
  while !todo.isEmpty do
    let v :: rest := todo | break
    todo := rest
    unless seen.contains v do
      seen := seen.insert v
      for i in s.homes.getD v [] do words := words.insert i
      if words.size > limit then return none
      todo := s.neighbors.getD v [] ++ todo
  return some words

end Vive.Core.SSA
