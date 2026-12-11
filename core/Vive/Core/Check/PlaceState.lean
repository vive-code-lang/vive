-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Check.PlaceKeys
import Vive.Core.IR.Operands
import Vive.Core.Loans

namespace Vive.Core.Check

/-- Opening or joining the fields in their original home changes the logical
    partition. A reference into that home continues to see the same object. -/
def partition (slot : Nat → Slot) (root : Nat) (members : List Nat) : Bool :=
  !members.isEmpty && members.zipIdx.all fun (i,j) => (slot i).placeHome == some (root,j)

/-- Opening field places leaves the value in its original home. Its
    nominal obligation survives even when the fields own nothing. -/
def keepsOwner (r : Record) : Bool := r.isResource || r.disposer.isSome

/-- Destruction order for whole owners, including projected homes. -/
@[inline] def ownerOrder (d : Proc) (slots : Array Slot) : List Nat :=
  let owners := d.slots.zipIdx.reverse.filterMap fun (slot, i) =>
    if slot.ty.owns then some i else none
  if slots.any (·.placeHome.isSome) then
    let addresses := Slot.addresses slots
    owners.mergeSort (fun a b => compare addresses[a]! addresses[b]! != .lt)
  else owners

/-- Root multiplicities serve exact and mutable loan checks. The
    place tables count loans at a label and beneath a prefix. -/
structure PlaceLoans where
  roots : Std.HashMap Nat Nat := {}
  mutableRoots : Std.HashMap Nat Nat := {}
  homes : Std.HashMap Nat Nat := {}
  subtrees : Std.HashMap Nat Nat := {}
  deriving Inhabited

def PlaceLoans.adjust (counts : Std.HashMap Nat Nat) (root : Nat) (add : Bool) :=
  let n := counts.getD root 0
  if add then counts.insert root (n+1) else if n ≤ 1 then counts.erase root else counts.insert root (n-1)

def PlaceLoans.adjustAll (counts : Std.HashMap Nat Nat) (keys : List Nat) (add : Bool) :=
  keys.foldl (fun table key => adjust table key add) counts

def PlaceLoans.change (loans : PlaceLoans) (places : Option Places) (slot : Slot)
    (parent : Nat) (add : Bool) : PlaceLoans :=
  let roots := adjust loans.roots parent add
  let mutableRoots := if slot.ty.isExclusiveView then adjust loans.mutableRoots parent add else loans.mutableRoots
  match places with
  | none => {loans with roots,mutableRoots}
  | some ps =>
    let path := ps.path parent
    let homes := adjust loans.homes path.head! add
    let subtrees := adjustAll loans.subtrees path add
    {roots,mutableRoots,homes,subtrees}

def PlaceLoans.ofState (places : Option Places) (slots : Array Slot) (state : Array SlotState) : PlaceLoans := Id.run do
  let mut loans : PlaceLoans := {}
  for h : i in [:state.size] do
    if state[i] matches .vacant | .live | .maybeScalar then continue
    for parent in state[i].parents do
      loans := loans.change places slots[i]! parent true
  return loans

@[inline] def PlaceLoans.writes (op : Op) := op.foldOperands [] (fun changed role i => match role with
  | .read | .address => changed | _ => i :: changed) (fun acc _ => acc)

@[inline] def PlaceLoans.replaceParents (loans : PlaceLoans) (places : Option Places)
    (slots : Array Slot) (i : Nat) (before value : SlotState) : PlaceLoans := Id.run do
  let mut loans := loans
  for parent in before.parents do loans := loans.change places slots[i]! parent false
  for parent in value.parents do loans := loans.change places slots[i]! parent true
  return loans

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
    loans := loans.replaceParents places slots i before value
  return loans

theorem PlaceLoans.after_one (loans : PlaceLoans) (h : writes op = [i]) :
    loans.after places slots old next op =
      if old[i]! == next[i]! then loans
      else loans.replaceParents places slots i old[i]! next[i]! := by
  simp [after, h, Id.run]
  split
  · cases h
  · by_cases same : old[i]! = next[i]! <;> simp [same]

/-- Only a strict ancestor or a different active slot at or below
    this location can cause an overlap. Confirm candidates against
    their full addresses when reporting a loan conflict. -/
def PlaceLoans.overlaps (loans : PlaceLoans) (ps : Places) (i : Nat) : Bool :=
  let path := ps.path i
  loans.subtrees.getD path.head! 0 > loans.roots.getD i 0 || path.tail.any loans.homes.contains

/-- A read or borrow through a containing object may select a disjoint field. -/
def Places.inspects (ps : Places) (op : Op) (i lender : Nat) : Bool :=
  ps.overlaps i lender && match op with
    | .scalar _ (.project _ path) | .borrow _ _ path =>
      let a := ps.get i
      let b := ps.get lender
      let selected := {a with fields := path.fieldsRev ++ a.fields, depth := path.fieldsRev.length + a.depth}
      b.covers selected || selected.covers b
    | _ => true

@[inline] def PlaceLoans.exclusiveRoot? (loans : PlaceLoans) (places : Option Places)
    (op : Op) (i : Nat) : Option Nat :=
  if loans.mutableRoots.contains i then some i else
    places.bind fun ps =>
      if loans.overlaps ps i then loans.mutableRoots.keys.find? (ps.inspects op i) else none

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

/-- Find the first blocking loan and where it was bound. Lookup runs
    only after the indexed permission check fails. -/
def TransferScope.blockingLoan? (scope : TransferScope) (pc : Nat) (states : Array SlotState)
    (blocks : Nat → SlotState → Bool) : Option (SlotState × String) := Id.run do
  for h : i in [:states.size] do
    if blocks i states[i] then return some (states[i],scope.finishLoan pc i)
  return none

def TransferScope.loanNote (scope : TransferScope) (pc : Nat) (states : Array SlotState)
    (blocks : Nat → SlotState → Bool) : String :=
  ((scope.blockingLoan? pc states blocks).map Prod.snd).getD ""

def inPlace (slot : Nat → Slot) : Op → Bool
  | .pack root fields | .unpack root fields => partition slot root fields
  | _ => false

def placeOperands (op : Op) := op.foldOperands [] (fun xs role i => (role,i) :: xs) (fun xs _ => xs)

def checkPlaceLoan (scope : TransferScope) (pc : Nat) (ps : Places)
    (states : Array SlotState) (loans : PlaceLoans) (i : Nat) : Result Unit := do
  if loans.overlaps ps i then
    if let some holder := states.findIdx? (fun s => s.parents.any (ps.overlaps i)) then
      let other := (states[holder]!.parents.find? (ps.overlaps i)).get!
      throw s!"'{(scope.slot i).name}' overlaps a live loan of '{(scope.slot other).name}'{scope.finishLoan pc holder}"

def checkPlaceOperands (scope : TransferScope) (ps : Places) (touched : List (IR.Role × Nat)) (i : Nat) : Result Unit :=
  match touched.find? (fun (_,j) => ps.overlaps i j) with
  | some (_,other) => .error s!"overlapping places '{(scope.slot i).name}' and '{(scope.slot other).name}'"
  | none => .ok ()

def checkPlaceAccess (scope : TransferScope) (pc : Nat) (ps : Places)
    (states : Array SlotState) (loans : PlaceLoans) (op : Op) : Result Unit := do
  if inPlace scope.slot op then return
  let touched := placeOperands op
  for (role,i) in touched do
    if role matches .read | .address then continue
    checkPlaceLoan scope pc ps states loans i
    checkPlaceOperands scope ps touched i

end Vive.Core.Check
