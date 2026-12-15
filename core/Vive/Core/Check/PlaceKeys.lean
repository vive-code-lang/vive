-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Slot

/-! A physical place is a root followed by field indices. Reversing
    the field path lets a child share storage with its parent. The
    loan index assigns labels to the branching prefixes of a path. -/
namespace Vive.Core.Check

/-- Opening or joining the fields in their original home changes the logical
    partition. A reference into that home continues to see the same object. -/
def partition (slot : Nat → Slot) (root : Nat) (members : List Nat) : Bool :=
  !members.isEmpty && members.zipIdx.all fun (i,j) => (slot i).placeHome == some (root,j)

/-- Opening field places leaves the value in its original home. Its
    nominal obligation survives even when the fields own nothing. -/
def keepsOwner (r : Record) : Bool := r.isResource || r.disposer.isSome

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

def nodes (tree : Branches) (slots : Array Slot) :=
  Slot.indexHomes slots base fun xs p f => field tree (xs[p]?.getD (base 0)) f

theorem indexed (tree : Branches) (slots : Array Slot) :
    nodes tree slots = (Slot.addresses slots).map (node tree) := by
  unfold nodes Slot.addresses Slot.indexHomes
  apply Array.foldl_hom (Array.map (node tree)) (init := Array.emptyWithCapacity slots.size)
  intro xs s
  simp only [Array.map_push,Array.size_map]
  cases s.placeHome with
  | none => rfl
  | some edge =>
    obtain ⟨p,f⟩ := edge
    simp only [getElem!_def,Array.getElem?_map]
    cases hit : xs[p]? <;> simp [node,List.foldl_append,getElem!_def,hit]
    rfl

end PlaceTree

structure Places where
  nodes : Array PlaceTree.Node
  valid : ∃ tree, ∃ locations : Array Address, nodes = locations.map (PlaceTree.node tree)

def Places.ofSlots (slots : Array Slot) : Option Places :=
  if slots.any (·.placeHome.isSome) then
    let tree := PlaceTree.branches slots
    some ⟨PlaceTree.nodes tree slots,tree,Slot.addresses slots,PlaceTree.indexed tree slots⟩
  else none

theorem Places.ofSlots_isSome (slots : Array Slot) :
    (Places.ofSlots slots).isSome = slots.any (·.placeHome.isSome) := by
  unfold Places.ofSlots
  cases eq : slots.any (·.placeHome.isSome) <;> simp only [eq,Bool.false_eq_true,if_false,if_true,pure_bind] <;> rfl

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

