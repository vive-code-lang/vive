-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess

namespace Vive.Core.WindowSeparation

/-- A set of nonempty byte windows has two ways to end before the next
    start. Every end must fit a literal start, or every member must be the
    zero-based prefix ending at the same symbolic start. -/
structure Ends where
  literal : Option Nat
  symbol : Option Nat

def Ends.ofWindow : Option CallWindow → Ends
  | none => ⟨none,none⟩
  | some w => match w.start,w.count with
    | .lit i,.lit n => ⟨some (i.toNat+n.toNat),none⟩
    | .lit i,.reg k => ⟨none,if i == 0 then some k else none⟩
    | _,_ => ⟨none,none⟩

def Ends.join (x y : Ends) : Ends :=
  ⟨x.literal.bind (fun l => y.literal.map (max l)), if x.symbol == y.symbol then x.symbol else none⟩

def Ends.before (x : Ends) : Option CallWindow → Bool
  | none => false
  | some w => match w.start with
    | .lit k => x.literal.any (· ≤ k.toNat)
    | .reg k => x.symbol == some k

def emptyWindow (w : Option CallWindow) := w.any (fun p => p.count == .lit 0)

abbrev WindowEnds := Option Ends

def addEnd (xs : WindowEnds) (w : Option CallWindow) : WindowEnds :=
  if emptyWindow w then xs else
    let v := Ends.ofWindow w
    some (xs.elim v (·.join v))

def fits (xs : WindowEnds) (w : Option CallWindow) := emptyWindow w || xs.all (·.before w)

inductive WindowGroup where
  | empty | scalars | unique
  | views (all exclusive : WindowEnds)

def WindowGroup.accept : WindowGroup → WindowActual → Bool
  | .empty,_ => true
  | .scalars,a => a.formal.isScalar
  | .unique,_ => false
  | .views all exclusive,a =>
    a.formal.isByteView && fits (if a.formal.byteCarrier == .bytes then exclusive else all) a.window

def WindowGroup.add : WindowGroup → WindowActual → WindowGroup
  | .empty,a =>
    if a.formal.isScalar then .scalars else if a.formal.isByteView then
      .views (addEnd none a.window) (if a.formal.byteCarrier == .bytes then none else addEnd none a.window)
    else .unique
  | .views all exclusive,a =>
    .views (addEnd all a.window) (if a.formal.byteCarrier == .bytes then exclusive else addEnd exclusive a.window)
  | other,_ => other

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

private structure Boundaries where
  size : Nat := 0
  starts : Std.HashMap Nat Nat := {}
  ends : Std.HashMap Nat Nat := {}
  symbolicStarts : Std.HashMap Nat Nat := {}
  prefixes : Std.HashMap Nat Nat := {}

private def lowerBound (keys : Array Nat) (n : Nat) (upper := false) : Nat := Id.run do
  let mut lo := 0
  let mut hi := keys.size
  while lo < hi do
    let mid := (lo+hi)/2
    let k := keys[mid]!
    if k < n || (upper && k == n) then lo := mid+1 else hi := mid
  return lo

/-- Prefix sums on the compressed, nonnegative literal byte coordinates. -/
private def bump (tree : Std.HashMap Nat Nat) (at_ stop : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut tree := tree
  let mut i := at_+1
  while i ≤ stop do
    tree := tree.alter i fun c => some (c.getD 0 + 1)
    i := i + (i - (i &&& (i-1)))
  return tree

private def total (tree : Std.HashMap Nat Nat) (stop : Nat) : Nat := Id.run do
  let mut i := stop
  let mut count := 0
  while i != 0 do
    count := count + tree.getD i 0
    i := i &&& (i-1)
  return count

private def Boundaries.insert (b : Boundaries) (keys : Array Nat) (a : WindowActual) : Boundaries := Id.run do
  if emptyWindow a.window then return b
  let mut b := {b with size := b.size+1}
  let some w := a.window | return b
  match w.start with
  | .lit k =>
    b := {b with starts := bump b.starts (lowerBound keys k.toNat) keys.size}
    match w.count with
    | .lit n => b := {b with ends := bump b.ends (lowerBound keys (k.toNat+n.toNat)) keys.size}
    | .reg v => if k == 0 then
        b := {b with prefixes := b.prefixes.alter v fun c => some (c.getD 0+1)}
  | .reg k => b := {b with symbolicStarts := b.symbolicStarts.alter k fun c => some (c.getD 0+1)}
  return b

private def Boundaries.disjoint (b : Boundaries) (keys : Array Nat) (a : WindowActual) : Nat := Id.run do
  if emptyWindow a.window then return b.size
  let some w := a.window | return 0
  match w.start with
  | .reg k => return b.prefixes.getD k 0
  | .lit start =>
    let before := total b.ends (lowerBound keys start.toNat true)
    match w.count with
    | .lit count => return before + total b.starts keys.size - total b.starts (lowerBound keys (start.toNat+count.toNat))
    | .reg k => return before + (if start == 0 then b.symbolicStarts.getD k 0 else 0)

private structure Suffix where
  size : Nat := 0
  scalars : Nat := 0
  views : Nat := 0
  all : Boundaries := {}
  exclusive : Boundaries := {}

private def Suffix.conflicts (s : Suffix) (a : WindowActual) (keys : Array Nat) :=
  if a.formal.isScalar then s.size != s.scalars
  else if a.formal.isByteView then
    let others := if a.formal.byteCarrier == .bytes then s.exclusive else s.all
    s.size != s.views || others.disjoint keys a != others.size
  else s.size != 0

private def Suffix.insert (s : Suffix) (a : WindowActual) (keys : Array Nat) : Suffix :=
  let s := {s with size := s.size+1}
  if a.formal.isScalar then {s with scalars := s.scalars+1}
  else if a.formal.isByteView then {s with
    views := s.views+1
    all := s.all.insert keys a
    exclusive := if a.formal.byteCarrier == .bytes then s.exclusive else s.exclusive.insert keys a}
  else s

/-- The original diagnostic singles out the first conflicting pair in
    source order. Count its ordered witnesses in the suffix, then inspect
    only that one source row to recover its first later operand. -/
def firstConflict (xs : List WindowActual) : Option (WindowActual × WindowActual) := Id.run do
  let keys := (xs.foldl (fun (keys : Std.HashSet Nat) a => match a.window with
    | some w => match w.start,w.count with
      | .lit k,.lit n => (keys.insert k.toNat).insert (k.toNat+n.toNat)
      | .lit k,_ => keys.insert k.toNat
      | _,_ => keys
    | none => keys) {}).toList.toArray.qsort (· < ·)
  let mut homes : Std.HashMap Nat Suffix := {}
  let mut first := none
  let mut tail := []
  for a in xs.reverse do
    let suffix := homes.getD a.slot {}
    if suffix.conflicts a keys then first := some (a,tail)
    -- Release the old group inside the update so its boundary tables can be reused.
    homes := homes.alter a.slot fun old => some ((old.getD {}).insert a keys)
    tail := a :: tail
  return first.bind fun (a,rest) => (rest.find? fun b => !a.compatible b).map (a,·)

end Vive.Core.WindowSeparation
