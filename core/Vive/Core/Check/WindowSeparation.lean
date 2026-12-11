-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess

namespace Vive.Core.WindowSeparation

/-- Among nonempty byte windows, a sweep needs a literal bound or one
    common symbolic boundary. Whole descriptors have no known boundary. -/
inductive Boundary where
  | empty | unknown | literal (value : Nat) | symbol (slot : Nat)

namespace Boundary

def start : Arg → Boundary
  | .lit i => .literal i.toNat
  | .reg k => .symbol k

def stop : Arg → Arg → Boundary
  | .lit i,.lit n => .literal (i.toNat + n.toNat)
  | .lit i,.reg k => if i == 0 then .symbol k else .unknown
  | _,_ => .unknown

def ofWindow (w : Option CallWindow) (atStart : Bool) : Boundary :=
  match w with
  | none => .unknown
  | some w =>
    if w.count == .lit 0 then .empty
    else if atStart then start w.start else stop w.start w.count

/-- Maintain the largest end going forward or the smallest start going back. -/
def join (x y : Boundary) (backward : Bool) : Boundary :=
  match x,y with
  | .empty,b | b,.empty => b
  | .literal i,.literal j => .literal (if backward then min i j else max i j)
  | .symbol i,.symbol j => if i == j then x else .unknown
  | _,_ => .unknown

def precedes (x y : Boundary) (backward : Bool) : Bool :=
  match x,y with
  | .empty,_ | _,.empty => true
  | .literal i,.literal j => if backward then j ≤ i else i ≤ j
  | .symbol i,.symbol j => i == j
  | _,_ => false

def fits (bound : Boundary) (w : Option CallWindow) (backward : Bool) : Bool :=
  match bound with
  | .empty => true
  | _ => bound.precedes (ofWindow w (!backward)) backward

end Boundary

/-- A shared view needs separation only from exclusive views of its slot.
    An exclusive view needs separation from every view of that slot. -/
inductive WindowGroup where
  | empty | scalars | unique
  | views (all exclusive : Boundary)

namespace WindowGroup

def accept (g : WindowGroup) (a : WindowActual) (backward := false) : Bool :=
  match g with
  | .empty => true
  | .scalars => a.formal.isScalar
  | .unique => false
  | .views all exclusive =>
    a.formal.isByteView && (if a.formal.byteCarrier == .bytes then exclusive else all).fits a.window backward

def addView (all exclusive : Boundary) (a : WindowActual) (backward : Bool) :=
  let bound := Boundary.ofWindow a.window backward
  views (all.join bound backward)
    (if a.formal.byteCarrier == .bytes then exclusive else exclusive.join bound backward)

/-- Scanning past a conflict can mix scalars and views. Every further
    operand then conflicts with at least one member of that slot group. -/
def add (g : WindowGroup) (a : WindowActual) (backward := false) : WindowGroup :=
  match g with
  | .empty =>
    if a.formal.isScalar then .scalars
    else if a.formal.isByteView then addView .empty .empty a backward
    else .unique
  | .views all exclusive =>
    if a.formal.isByteView then addView all exclusive a backward else .unique
  | .scalars => if a.formal.isScalar then .scalars else .unique
  | .unique => .unique

end WindowGroup

abbrev WindowIndex := Std.HashMap Nat WindowGroup
def sweepConflict (p : WindowIndex) : List WindowActual → Option WindowActual
  | [] => none
  | a :: rest =>
    let group := p.getD a.slot .empty
    if group.accept a then sweepConflict (p.insert a.slot (group.add a)) rest else some a

/-- Sweep literal starts first, then register starts, then whole descriptors. -/
def startsLE (a b : WindowActual) : Bool :=
  match a.window,b.window with
  | _,none => true
  | none,some _ => false
  | some x,some y => match x.start,y.start with
    | .lit i,.lit j => i ≤ j
    | .reg i,.reg j => i ≤ j
    | .lit _,.reg _ => true
    | .reg _,.lit _ => false

def ordered : List WindowActual → Bool
  | a :: rest@(b :: _) => startsLE a b && ordered rest
  | _ => true

def conflict (xs : List WindowActual) :=
  sweepConflict {} (if ordered xs then xs else xs.mergeSort startsLE)

/-- Retain the earliest source row with an incompatible operand among
    the rows already visited in this sweep. -/
def firstHit (backward : Bool) (p : WindowIndex) (first : Nat) : List (WindowActual × Nat) → Nat
  | [] => first
  | (a,i) :: rest =>
    let group := p.getD a.slot .empty
    let best := if group.accept a backward then first else min i first
    firstHit backward (p.insert a.slot (group.add a backward)) best rest

/-- The two sweeps consider both participants in each incompatible pair.
    If all pairs are compatible, the index stays at the end of the list. -/
def firstIndex (xs : List WindowActual) : Nat :=
  let rows := if ordered xs then xs.zipIdx else xs.zipIdx.mergeSort (fun a b => startsLE a.1 b.1)
  let first := firstHit false {} xs.length rows
  firstHit true {} first rows.reverse

/-- Find the first later witness for the earliest participant in source order. -/
def firstConflict (xs : List WindowActual) : Option (WindowActual × WindowActual) :=
  match xs.drop (firstIndex xs) with
  | [] => none
  | a :: rest => (rest.find? fun b => !a.compatible b).map (a,·)

end Vive.Core.WindowSeparation
