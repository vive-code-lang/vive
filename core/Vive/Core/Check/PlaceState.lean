-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands
import Vive.Core.Loans

namespace Vive.Core.Check

/-- Opening or joining the fields in their original home changes the logical
    partition. A reference into that home continues to see the same object. -/
def partition (slot : Nat → Slot) (root : Nat) (members : List Nat) : Bool :=
  !members.isEmpty && members.zipIdx.all fun (i,j) => (slot i).placeHome == some (root,j)

/-- Destruction order for whole owners, including projected homes. -/
@[inline] def ownerOrder (d : Proc) (slots : Array Slot) : List Nat :=
  let owners := d.slots.zipIdx.reverse.filterMap fun (slot, i) =>
    if slot.ty.owns then some i else none
  if slots.any (·.placeHome.isSome) then
    let addresses := Slot.addresses slots
    owners.mergeSort (fun a b => compare addresses[a]! addresses[b]! != .lt)
  else owners

/-- Containment in the projection forest is exactly ancestor/descendant overlap. -/
structure Places where
  first : Array Nat
  stop : Array Nat

def Places.ofSlots (slots : Array Slot) : Option Places := Id.run do
  unless slots.any (·.placeHome.isSome) do return none
  let mut children := Array.replicate slots.size ([] : List Nat)
  let mut work := []
  for (s,i) in slots.toList.zipIdx do
    if let some (parent,_) := s.placeHome then
      children := children.modify parent (i :: ·)
    else work := (i,false) :: work
  let mut order := 0
  let mut first := Array.replicate slots.size 0
  let mut stop := Array.replicate slots.size 0
  while true do
    let (i,leaving) :: rest := work | break
    if leaving then
      stop := stop.set! i order
      work := rest
    else
      first := first.set! i order
      order := order+1
      work := children[i]!.foldl (fun xs c => (c,false) :: xs) ((i,true) :: rest)
  return some ⟨first,stop⟩

private def Places.overlaps (ps : Places) (a b : Nat) : Bool :=
  a != b && ps.first[a]! < ps.stop[b]! && ps.first[b]! < ps.stop[a]!

/-- Active loan counts by root. A preorder index locates a live descendant,
    and endpoint deltas count live strict ancestors of a projected place. -/
structure PlaceLoans where
  roots : Std.HashMap Nat Nat := {}
  mutableRoots : Std.HashMap Nat Nat := {}
  descendants : Std.TreeSet Nat := {}
  ancestors : Std.HashMap Nat Int := {}
  deriving Inhabited

def PlaceLoans.adjust (counts : Std.HashMap Nat Nat) (root : Nat) (add : Bool) :=
  let n := counts.getD root 0
  if add then counts.insert root (n+1) else if n ≤ 1 then counts.erase root else counts.insert root (n-1)

private def endpoint (tree : Std.HashMap Nat Int) (rank stop : Nat) (by_ : Int) := Id.run do
  let mut i := rank+1
  let mut tree := tree
  while i ≤ stop do
    let next := tree.getD i 0 + by_
    tree := if next == 0 then tree.erase i else tree.insert i next
    i := i + (i - (i &&& (i-1)))
  return tree

def PlaceLoans.change (loans : PlaceLoans) (places : Option Places) (slot : Slot)
    (parent : Nat) (add : Bool) : PlaceLoans := Id.run do
  let prior := loans.roots.contains parent
  let roots := adjust loans.roots parent add
  let mutableRoots := if slot.ty.isExclusiveView then adjust loans.mutableRoots parent add else loans.mutableRoots
  let mut loans := {loans with roots,mutableRoots}
  let some ps := places | return loans
  unless prior != roots.contains parent do return loans
  let first := ps.first[parent]!
  let stop := ps.stop[parent]!
  let descendants := if add then loans.descendants.insert first else loans.descendants.erase first
  let delta : Int := if add then 1 else -1
  let ancestors := endpoint (endpoint loans.ancestors (first+1) ps.first.size delta) stop ps.first.size (-delta)
  return {loans with descendants,ancestors}

def PlaceLoans.ofState (places : Option Places) (slots : Array Slot) (state : Array SlotState) : PlaceLoans := Id.run do
  let mut loans : PlaceLoans := {}
  for h : i in [:state.size] do
    for parent in state[i].parents do
      loans := loans.change places slots[i]! parent true
  return loans

@[inline] def PlaceLoans.writes (op : Op) := op.foldOperands [] (fun changed role i => match role with
  | .read | .address => changed | _ => i :: changed) (fun acc _ => acc)

def PlaceLoans.after (loans : PlaceLoans) (places : Option Places) (slots : Array Slot)
    (old next : Array SlotState) (op : Op) : PlaceLoans := Id.run do
  if op matches .bank .cleanup then return ofState places slots next
  let mut loans := loans
  let mut done : Std.HashSet Nat := {}
  for i in writes op do
    let before := old[i]!
    let value := next[i]!
    if before == value then continue
    if done.contains i then continue
    done := done.insert i
    for parent in before.parents do loans := loans.change places slots[i]! parent false
    for parent in value.parents do loans := loans.change places slots[i]! parent true
  return loans

private def PlaceLoans.overlaps (loans : PlaceLoans) (ps : Places) (i : Nat) : Bool := Id.run do
  let start := ps.first[i]!
  if (loans.descendants.getGT? start).any (· < ps.stop[i]!) then return true
  let mut k := start+1
  let mut count := 0
  while k != 0 do
    count := count + loans.ancestors.getD k 0
    k := k &&& (k-1)
  return count > 0

/-- Fixed inputs shared across an entire procedure's ownership transfers. -/
structure TransferScope where
  program : Program
  decl : Proc
  slot : Nat → Slot
  bindingSites : (pc holder : Nat) → List String := fun _ _ => []

private def TransferScope.finishLoan (scope : TransferScope) (pc holder : Nat) : String :=
  let origin := match scope.bindingSites pc holder with
    | [] => ""
    | [site] => s!" (bound at {site})"
    | sites => s!" (possible bindings at {String.intercalate ", " sites})"
  s!". Finish using '{(scope.slot holder).name}'{origin} before this operation"

/-- Find an actual holder only when the indexed permission check fails. -/
def TransferScope.loanNote (scope : TransferScope) (pc : Nat) (states : Array SlotState)
    (blocks : Nat → SlotState → Bool) : String := Id.run do
  for h : i in [:states.size] do
    if blocks i states[i] then return scope.finishLoan pc i
  return ""

def checkPlaceAccess (scope : TransferScope) (pc : Nat) (ps : Places)
    (states : Array SlotState) (loans : PlaceLoans) (op : Op) : Result Unit := do
  match op with
  | .pack root fields | .unpack root fields => if partition scope.slot root fields then return
  | _ => pure ()
  let touched := op.foldOperands [] (fun xs role i => (role,i) :: xs) (fun xs _ => xs)
  for (role,i) in touched do
    if role matches .read | .address then continue
    if loans.overlaps ps i then
      for h : holder in [:states.size] do
        if let some other := states[holder].parents.find? (ps.overlaps i) then
          throw s!"'{(scope.slot i).name}' overlaps a live loan of '{(scope.slot other).name}'{scope.finishLoan pc holder}"
    if let some (_,other) := touched.find? (fun (_,j) => ps.overlaps i j) then
      throw s!"overlapping places '{(scope.slot i).name}' and '{(scope.slot other).name}'"


end Vive.Core.Check
