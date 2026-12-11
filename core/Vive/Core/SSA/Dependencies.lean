-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.Core.DeferredIndex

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

private structure Observation where
  pc : Nat
  home : Option Nat
  value : Option (Dependency × Nat)
  deriving Inhabited

/-- The order of first occurrences determines a bounded slice. A binary
    operation links a name to at most two neighbors. Index longer lists
    for membership while preserving the order of `List.insert`. -/
private structure Links (α : Type) [BEq α] [Hashable α] where
  order : List α := []
  seen : Option (Std.HashSet α) := none

@[inline] private def Links.insert [BEq α] [Hashable α] (s : Links α) (item : α) : Links α :=
  match s with
  | ⟨order,some seen⟩ =>
    let (found,seen) := seen.containsThenInsert item
    ⟨if found then order else item :: order,some seen⟩
  | ⟨order,none⟩ =>
    let items := order.insert item
    ⟨items,if items matches _::_::_::_ then some (.ofList items) else none⟩

private structure Node where
  homes : Links Nat := {}
  neighbors : Links Dependency := {}

private abbrev Nodes := Std.HashMap Dependency Node
private abbrev Observations := Std.HashMap Nat (List Observation)

structure Dependencies where
  private nodes : Thunk Nodes
  private observations : Observations

-- Share the hash table update across unary, binary and join operands.
@[noinline] private def Nodes.connect (s : Nodes) (operands : List (Option (Dependency × Nat))) : Nodes :=
  let used := operands.reduceOption
  used.foldl (fun nodes (v,home) => nodes.alter v fun old =>
    -- Unpack both fields before extending either set. Retaining the old
    -- node would force Lean to copy a shared set on every insertion.
    let ⟨homes,previous⟩ := old.getD {}
    let neighbors := used.foldl (fun seen (other,_) =>
      if other == v then seen else seen.insert other) previous
    some {homes := homes.insert home,neighbors}) s

/-- Multiple definitions of a source slot meet only through actual SSA
    arguments to the same block. -/
private def Nodes.build (g : Graph) : Nodes := Id.run do
  let mut graph : Nodes := {}
  for p in g.parameters do
    let some home := p.value.home? | continue
    let out := some (Dependency.value p.value, home)
    for input in p.inputs do
      graph := graph.connect [out, (name? input).map (·,input.home?.getD home)]
  for site in g.sites do
    match site.instruction with
    | .step (.set d a) .. => graph := graph.connect [destination d,source site a]
    | .step (.bin .add d a b) .. | .step (.bin .sub d a b) .. =>
      graph := graph.connect [destination d,source site a,source site b]
    | .step (.cmp _ a b) .. => graph := graph.connect [source site a,source site b]
    | _ => pure ()
  return graph

/-- Query extent observations before building the def-use links. Requests
    for unmeasured extents need no traversal of word definitions. -/
def Dependencies.build (g : Graph) : Dependencies := Id.run do
  let mut extents : Observations := {}
  let observe := fun (s : Observations) (extent : Nat) (m : Observation) =>
    s.alter extent fun ms => some (m :: ms.getD [])
  for h : pc in [:g.sites.size] do
    let site := g.sites[pc]
    match site.instruction with
    | .step (.len d buf) .. =>
      extents := observe extents buf.home ⟨pc,some d.home,destination d⟩
    | .step (.openWindow ⟨d,_,_,count,_⟩) .. =>
      let size := source site count
      extents := observe extents d.home ⟨pc,size.map Prod.snd,size⟩
    | _ => pure ()
  return ⟨deferredIndex (fun _ => Nodes.build g),extents⟩

private def addHomes (limit : Nat) (initial : Std.HashSet Nat) (homes : List Nat) :
    Std.HashSet Nat × Bool := Id.run do
  let mut words := initial
  for i in homes do
    if words.size >= limit && !words.contains i then return (words,false)
    words := words.insert i
  return (words,true)

def Dependencies.observes (s : Dependencies) (extent : Nat) := s.observations.contains extent

/-- Project SSA names onto their allocated homes. Keep the usable prefix
    when the projection fills up. Facts about omitted homes remain unknown. -/
def Dependencies.slice (s : Dependencies) (extents : Std.HashSet Nat) (roots : List Dependency)
    (homes : Std.HashSet Nat) (limit : Nat) : Std.HashSet Nat × Bool := Id.run do
  if homes.size > limit then return (homes,false)
  -- Each view already lists its observations in reverse source order.
  -- Add measured homes earliest first, then visit the latest names first.
  let newest := match extents.toList.filterMap (s.observations[·]?) with
    | [] => []
    | [row] => row
    | rows => (rows.flatten.toArray.qsort (fun a b => b.pc < a.pc)).toList
  let measuredHomes := newest.foldl (fun xs m => m.home.elim xs (· :: xs)) []
  let (measured,complete) := addHomes limit homes measuredHomes
  unless complete do return (measured,false)
  let mut words := measured
  let mut seen : Std.HashSet Dependency := {}
  let mut todo := (newest.filterMap (fun m => m.value.map Prod.fst)) ++ roots
  while !todo.isEmpty do
    let v :: rest := todo | break
    todo := rest
    unless seen.contains v do
      seen := seen.insert v
      let node := s.nodes.get.getD v {}
      let (next,covered) := addHomes limit words node.homes.order
      unless covered do return (next,false)
      words := next
      todo := if todo.isEmpty then node.neighbors.order else node.neighbors.order ++ todo
  return (words,true)

end Vive.Core.SSA
