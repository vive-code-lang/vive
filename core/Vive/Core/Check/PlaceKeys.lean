-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! A physical place is a root followed by field indices. Reversing
    the field path lets a child share storage with its parent. The
    loan index assigns labels to the branching prefixes of a path. -/
namespace Vive.Core.Check

abbrev Address := Nat × List Nat

def overlaps (locations : Array Address) (i j : Nat) : Bool :=
  let a := locations[i]?.getD (i,[])
  let b := locations[j]?.getD (j,[])
  i != j && a.1 == b.1 && (a.2.isPrefixOf b.2 || b.2.isPrefixOf a.2)

namespace PlaceTree

/-- Generated field groups use consecutive slots. Their base and
    branching flag provide compact labels for physical path prefixes.
    The final overlap comparison always uses the full field paths. -/
structure Branches where
  first : Array Nat
  forks : Array Bool

def branches (slots : Array Slot) : Branches := Id.run do
  let mut first := Array.replicate slots.size 0
  let mut forks := Array.replicate slots.size false
  for h : i in [:slots.size] do
    if let some (p,field) := slots[i].placeHome then
      if field == 0 then first := first.setIfInBounds p i else forks := forks.setIfInBounds p true
  return ⟨first,forks⟩

structure Node where
  root : Nat
  depth : Nat
  fields : List Nat
  edge : Nat
  labels : List Nat

def base (i : Nat) : Node := ⟨i,0,[],i,[i]⟩

def field (tree : Branches) (node : Node) (index : Nat) : Node :=
  let key := tree.first[node.edge]?.getD 0 + index
  let labels := if tree.forks[node.edge]?.getD false then key :: node.labels else node.labels
  ⟨node.root,node.depth+1,index::node.fields,key,labels⟩

def node (tree : Branches) (a : Address) := a.2.foldl (field tree) (base a.1)

private def step (tree : Branches) (xs : Array Node) (si : Slot × Nat) :=
  xs.push <| match si.1.placeHome with
    | some (p,f) => field tree (xs[p]?.getD (base 0)) f
    | none => base si.2

private def push (tree : Branches) (xs : Array Node) (s : Slot) := step tree xs (s,xs.size)

def nodes (tree : Branches) (slots : Array Slot) := slots.foldl (push tree) #[]

private theorem with_index (tree : Branches) (xs : List Slot) (init : Array Node) :
    xs.foldl (push tree) init = (xs.zipIdx init.size).foldl (step tree) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons s xs ih =>
    rw [List.foldl_cons,ih,List.zipIdx_cons,List.foldl_cons]
    simp only [push,step,Array.size_push]


private def address (xs : Array Address) (si : Slot × Nat) :=
  xs.push <| match si.1.placeHome with
    | some (p,f) => let (r,path) := xs[p]!; (r,path ++ [f])
    | none => (si.2,[])

private theorem walk (slots : Array Slot) : Slot.addresses slots = slots.toList.zipIdx.foldl address #[] := by
  simp [Slot.addresses,Id.run]
  rfl

private theorem one (tree : Branches) (xs : Array Address) (si : Slot × Nat) :
    (address xs si).map (node tree) = step tree (xs.map (node tree)) si := by
  simp only [step,address,Array.map_push]
  cases e : si.1.placeHome
  · rfl
  rename_i edge
  obtain ⟨p,f⟩ := edge
  simp only [getElem!_def,Array.getElem?_map]
  cases idx : xs[p]? <;> simp [node,List.foldl_append,getElem!_def,idx]
  rfl

theorem indexed (tree : Branches) (slots : Array Slot) : nodes tree slots = (Slot.addresses slots).map (node tree) := by
  have go (xs : List (Slot × Nat)) (acc : Array Address) :
      xs.foldl (step tree) (acc.map (node tree)) = (xs.foldl address acc).map (node tree) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,←one,ih]
  rw [walk,nodes,←Array.foldl_toList,with_index]
  exact go _ #[]

end PlaceTree

structure Places where
  nodes : Array PlaceTree.Node
  valid : ∃ tree, ∃ locations : Array Address, nodes = locations.map (PlaceTree.node tree)

def Places.ofSlots (slots : Array Slot) : Option Places :=
  if slots.any (·.placeHome.isSome) then
    let tree := PlaceTree.branches slots
    some ⟨PlaceTree.nodes tree slots,tree,Slot.addresses slots,PlaceTree.indexed tree slots⟩
  else none

@[inline] def Places.get (ps : Places) (i : Nat) := ps.nodes[i]?.getD (PlaceTree.base i)

def PlaceTree.Node.covers (a b : PlaceTree.Node) := a.fields == b.fields.drop (b.depth - a.depth)

def Places.overlaps (ps : Places) (i j : Nat) :=
  if i == j then false else
  let a := ps.get i
  let b := ps.get j
  a.root == b.root && (a.covers b || b.covers a)

/-- A shared label only triggers a scan. The full address determines
    whether a loan conflicts, including duplicate physical homes. -/
@[inline] def Places.path (ps : Places) (i : Nat) := (ps.get i).labels
@[inline] def Places.label (ps : Places) (i : Nat) := (ps.path i).head!

end Vive.Core.Check

