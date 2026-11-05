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
  measuredHomes : Array Nat := #[]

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
    {(state.connect [v]) with measuredHomes := state.measuredHomes.push home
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

private def addHomes (limit : Nat) (initial : Std.HashSet Nat) (homes : List Nat) :
    Std.HashSet Nat × Bool := Id.run do
  let mut words := initial
  for i in homes do
    if words.size >= limit && !words.contains i then return (words,false)
    words := words.insert i
  return (words,true)

/-- Project SSA names onto their allocated homes. Keep the usable prefix
    when the projection fills up. Facts about omitted homes remain unknown. -/
def Dependencies.slice (s : Dependencies) (roots : List Dependency) (homes : Std.HashSet Nat)
    (limit : Nat) : Std.HashSet Nat × Bool := Id.run do
  if homes.size > limit then return (homes,false)
  let (measured,complete) := addHomes limit homes s.measuredHomes.toList
  unless complete do return (measured,false)
  let mut words := measured
  let mut seen : Std.HashSet Dependency := {}
  let mut todo := s.measured ++ roots
  while !todo.isEmpty do
    let v :: rest := todo | break
    todo := rest
    unless seen.contains v do
      seen := seen.insert v
      let (next,covered) := addHomes limit words (s.homes.getD v [])
      unless covered do return (next,false)
      words := next
      todo := s.neighbors.getD v [] ++ todo
  return (words,true)

end Vive.Core.SSA
