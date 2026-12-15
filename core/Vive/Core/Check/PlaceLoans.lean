-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.Core.Loans.Projection
import Vive.Core.Check.PlaceKeys
import Vive.Core.Check.Flow.Operands
import Vive.Core.Loans.State

namespace Vive.Core.Check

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

def PlaceLoans.change (loans : PlaceLoans) (places : Option Places) (exclusive : Bool)
    (parent : Nat) (add : Bool) : PlaceLoans :=
  let roots := adjust loans.roots parent add
  let mutableRoots := if exclusive then adjust loans.mutableRoots parent add else loans.mutableRoots
  match places with
  | none => {loans with roots,mutableRoots}
  | some ps =>
    let path := ps.path parent
    let homes := adjust loans.homes path.head! add
    let subtrees := adjustAll loans.subtrees path add
    {roots,mutableRoots,homes,subtrees}

/-- All parents of a descriptor carry the same access mode. -/
def PlaceLoans.changeMany (loans : PlaceLoans) (places : Option Places)
    (slot : Slot) (parents : List Nat) (add : Bool) : PlaceLoans :=
  let exclusive := slot.ty.isExclusiveView
  parents.foldl (fun t p => t.change places exclusive p add) loans

/-- Build the index in one pass. For a single exact parent the update
    does not need a temporary list. -/
def PlaceLoans.ofState (places : Option Places) (slots : Array Slot) (state : Array SlotState) : PlaceLoans :=
  Analysis.Indexed.foldlArray state {} fun loans i slot =>
    if slot matches .vacant | .live | .maybeScalar then loans
    else match slot with
    | .child p _ | .loan (.exact p _) => loans.change places slots[i]!.ty.isExclusiveView p true
    | _ => loans.changeMany places slots[i]! slot.parents true

@[inline] def PlaceLoans.writes (op : Op) := op.foldOperands []
  (fun xs role i => if Flow.changed role then i :: xs else xs) (fun xs _ => xs)

def PlaceLoans.replaceParents (loans : PlaceLoans) (places : Option Places)
    (slots : Array Slot) (i : Nat) (before value : SlotState) : PlaceLoans :=
  let removed := before.parents
  let added := value.parents
  if removed.isEmpty && added.isEmpty then loans else
    let slot := slots[i]!
    let loans := loans.changeMany places slot removed false
    loans.changeMany places slot added true

abbrev PlaceLoans.Contents := Nat → SlotState

/-- An operation can name the same destination more than once. Its
    parent counts change only on the first visit. -/
structure PlaceLoans.Edits where
  seen : Std.HashSet Nat
  loans : PlaceLoans

@[inline] def PlaceLoans.applyOne (places : Option Places) (slots : Array Slot)
    (old next : Contents) (edit : Edits) (i : Nat) : Edits :=
  let before := old i
  let value := next i
  if before == value || edit.seen.contains i then edit
  else ⟨edit.seen.insert i, edit.loans.replaceParents places slots i before value⟩

def PlaceLoans.after (loans : PlaceLoans) (places : Option Places) (slots : Array Slot)
    (old next : Array SlotState) (op : Op) : PlaceLoans :=
  if Flow.refreshAll op then ofState places slots next
  else
    let visit := applyOne places slots (old[·]!) (next[·]!)
    match writes op with
    | [] => loans
    -- Projecting the index here lets the compiler omit the final set insertion.
    | [i] => (visit ⟨{}, loans⟩ i).loans
    | indices => (indices.foldl visit ⟨{}, loans⟩).loans

theorem PlaceLoans.after_one (loans : PlaceLoans) (h : writes op = [i]) :
    loans.after places slots old next op =
      if old[i]! == next[i]! then loans
      else loans.replaceParents places slots i old[i]! next[i]! := by
  simp [after, Flow.refreshAll, h, applyOne]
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

def SeparateFields (slots : Array Slot) (s : Array SlotState) (op : Op) (i : Nat) : Prop :=
  (op matches .object (.project ..)) ∧
  ∀ k : Fin s.size, slots[k.val]!.ty.isExclusiveView → i ∈ s[k.val]!.parents → op.projectsApart i s[k.val]!

instance : Decidable (SeparateFields slots s op i) := by unfold SeparateFields; infer_instance

@[inline] def PlaceLoans.exclusiveRoot? (loans : PlaceLoans) (places : Option Places)
    (slots : Array Slot) (s : Array SlotState) (op : Op) (i : Nat) : Option Nat :=
  if loans.mutableRoots.contains i && !decide (SeparateFields slots s op i) then some i else
    places.bind fun ps =>
      if loans.overlaps ps i then loans.mutableRoots.keys.find? (fun j => i != j && ps.inspects op i j) else none

end Vive.Core.Check
