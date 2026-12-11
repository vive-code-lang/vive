-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Check.CallAccess

namespace Vive.Core.Loops

/-- An allocation site describes a family of dynamic allocations. Equal site
    names permit a relative interval proof, never a must-alias conclusion. -/
inductive BackingRoot where
  | formal (i : Nat)
  | literal (region : Nat)
  | linked (symbol : String)
  | allocation (pc : Nat)
  | local (i : Nat)
  deriving BEq, Inhabited, Repr

/-- Sites where the view descends from the first or the second result
of a checked split. New descendants reuse their parent's histories. -/
structure SplitHistory where
  left : BitMask := 0
  right : BitMask := 0
  deriving DecidableEq, BEq, Inhabited, Repr

namespace SplitHistory

def contains (s : SplitHistory) (pc : Nat) (side : Bool) : Bool :=
  (if side then s.right else s.left).contains pc

def inherit (s : SplitHistory) (pc : Nat) (side : Bool) : SplitHistory :=
  if side then {s with right := s.right ||| BitMask.bit pc}
  else {s with left := s.left ||| BitMask.bit pc}

def intersect (s t : SplitHistory) : SplitHistory :=
  if s = t then s else ⟨s.left &&& t.left, s.right &&& t.right⟩

def apart (s t : SplitHistory) : Bool :=
  s.left &&& t.right != 0 || s.right &&& t.left != 0

end SplitHistory

/-- Offsets are relative to the root in its storage units. An unknown offset
    still retains the provenance shared by all incoming paths. -/
structure Backing where
  root : BackingRoot
  offset : Option Nat := some 0
  size : Option Nat := none
  splits : SplitHistory := {}
  deriving BEq, Inhabited, Repr

def Backing.common (a b : Option Backing) : Option Backing := do
  let a ← a
  let b ← b
  guard (a.root == b.root)
  return ⟨a.root, if a.offset == b.offset then a.offset else none,
    if a.size == b.size then a.size else none, a.splits.intersect b.splits⟩

private abbrev Row := Array (Option Backing)

structure Backings (p : CheckedProc) where
  private indices : Array (Option Nat)
  private rows : Array (Option Row)

def Backings.at? (b : Backings p) (pc slot : Nat) : Option Backing := do
  let row ← (b.rows[pc]?).join
  let j ← (b.indices[slot]?).join
  (row[j]?).join

private def parent? : Op → Option (Nat × Nat)
  | .move src dst | .openSpan dst src .. | .openSlice dst src .. | .openWindow ⟨dst,src,_,_,_⟩
  | .borrow dst src ⟨false,[]⟩ => some (dst,src)
  | _ => none

private abbrev SplitSites := Std.HashMap Nat LoanSplit

private def splitSite? (effects : EffectPlan) (op : Op) : Option LoanSplit := do
  let .call name [] args windows := op | none
  let cut ← (effects.summary name args.length).split?
  cut.actual? args windows

private def dependencies (effects : EffectPlan) (p : CheckedProc) (wanted : Array Nat) :
    Array Nat × SplitSites := Id.run do
  let mut sources : Array (List Nat) := Array.replicate p.decl.slots.length []
  let mut sites : SplitSites := {}
  for pc in [:p.code.size] do
    if let .step op .. := p.code[pc]! then
      if let some (dst,src) := parent? op then sources := sources.modify dst (src :: ·)
      else if let some cut := splitSite? effects op then
        sites := sites.insert pc cut
        sources := sources.modify cut.left (cut.parent :: ·)
        sources := sources.modify cut.right (cut.parent :: ·)
  let mut seen : BitMask := 0
  let mut pending := wanted.toList
  let mut selected := #[]
  while true do
    let i :: rest := pending | break
    pending := rest
    unless seen.contains i do
      seen := seen ||| BitMask.bit i
      selected := selected.push i
      pending := sources[i]! ++ pending
  return (selected,sites)

private def word? (p : CheckedProc) (pc : Nat) : Arg → Option Nat
  | .lit w => some w.toNat
  | .reg i => match p.graph.valueAt? pc i with | some (.literal w) => some w.toNat | _ => none

def Backing.entry (p : CheckedProc) (slots : Array Slot) (i : Nat) : Option Backing := do
  let s := slots[i]!
  if i < p.decl.args.length && s.live && !s.ty.isScalar then return {root := .formal i}
  match ← s.byteSource with
  | .input j => return {root := .formal j}
  | .literal b =>
    if let some (symbol,extent) := b.linked then
      return {root := .linked symbol, size := some extent}
    return {root := .literal b.region, size := some b.data.size}

private def Backing.subrange (b : Backing) (start count : Option Nat) : Backing :=
  {b with offset := (· + ·) <$> b.offset <*> start, size := count}

def Backing.generated? (p : CheckedProc) (slots : Array Slot) (pc : Nat)
    (get : Nat → Option Backing) (op : Op) : Option (Nat × Backing) := do
  match op with
  | .move src dst => return (dst, ← get src)
  | .openSpan dst src a n | .openSlice dst src a n | .openWindow ⟨dst,src,a,n,none⟩ =>
    return (dst,(← get src).subrange (word? p pc a) (word? p pc n))
  | .openWindow ⟨dst,src,_,n,some _⟩ =>
    -- The origin names the first row. The selected row may start elsewhere.
    return (dst,(← get src).subrange none (word? p pc n))
  | .borrow dst src ⟨false,[]⟩ =>
    if slots[src]!.ty.isScalar then return (dst,{root := .local src, size := some 1})
    return (dst, ← get src)
  | .alloc dst n | .sinit dst n => return (dst,{root := .allocation pc, size := word? p pc n})
  | .fromWords dst words => return (dst,{root := .allocation pc, size := some words.length})
  | .init dst _ => return (dst,{root := .allocation pc, size := some 0})
  | .put dst _ => return (dst,{(← get dst) with size := none})
  | _ => none

@[inline] def Backing.transfer (cursor : EffectCursor) (p : CheckedProc) (slots : Array Slot)
    (indices : Array (Option Nat)) (sel : Array Nat) (sites : SplitSites)
    (pc : Nat) (incoming : Row) (exit : SSA.Exit) : Row :=
  match p.code[pc]! with
  | .step op .. =>
    let get := fun i => indices[i]!.bind fun j => incoming[j]!
    let put := fun (r : Row) (i : Nat) v => (indices[i]!).elim r fun j => r.set! j v
    let changed := cursor.onOp op exit
    let kept := if changed.external then Array.replicate sel.size none
      else if changed.descriptors != 0 then
        incoming.mapIdx fun j value => if changed.descriptors.contains sel[j]! then none else value
      else incoming
    if exit != .success then kept else
    let out := match sites[pc]? with
      | none => kept
      | some cut => if changed.external then kept else
        let child (side : Bool) := (get cut.parent).map fun b =>
          {root := b.root, offset := none, splits := b.splits.inherit pc side : Backing}
        put (put kept cut.left (child false)) cut.right (child true)
    match Backing.generated? p slots pc get op with
    | none => out
    | some (home,view) => put out home (some view)
  | _ => incoming

private abbrev Rows := Array (Option Row)
private abbrev State := List Nat × Rows

@[inline] def Backing.arrive (step : SSA.Exit → Row) (st : State) (to : Nat × SSA.Exit) : State :=
  let (work,rows) := st
  let (dst,exit) := to
  let out := step exit
  let merged := (rows[dst]!).elim out fun old => old.zipWith Backing.common out
  if rows[dst]! != some merged then (dst :: work, rows.set! dst (some merged)) else (work,rows)

@[specialize] def Backing.solve (next : Nat → Row → SSA.Exit → Row) (p : CheckedProc)
    (work : List Nat) (rows : Rows) : Option Rows :=
  match work with
  | [] => some rows
  | pc :: rest =>
    let step := next pc rows[pc]!.get!
    let state := (SSA.successors p.code[pc]!).foldl (Backing.arrive step) (rest,rows)
    solve next p state.1 state.2
partial_fixpoint

/-- Solve only the requested places and the places from which their windows
    can be derived. Each join can lose an exact offset, extent, or root once.
    A failed preflight preserves the original row, even if the callee's
    ordinary refusal replaces a descriptor at the very same destination. -/
def _root_.Vive.Core.EffectPlan.backings (effects : EffectPlan) (p : CheckedProc) (wanted : Array Nat) : Backings p := Id.run do
  let slots := p.decl.slots.toArray
  let cursor := effects.atProc p
  let (selected,sites) := dependencies effects p wanted
  let mut indices : Array (Option Nat) := Array.replicate slots.size none
  for (i,j) in selected.toList.zipIdx do indices := indices.set! i (some j)
  let mut rows : Array (Option Row) := Array.replicate p.code.size none
  if p.code.isEmpty || selected.isEmpty then return ⟨indices,rows⟩
  rows := rows.set! 0 (some (selected.map (Backing.entry p slots)))
  let result := Backing.solve (Backing.transfer cursor p slots indices selected sites) p [0] rows
  return ⟨indices, result.getD #[]⟩

def Backing.apart (a b : Backing) : Bool :=
  a.root == b.root && (a.size == some 0 || b.size == some 0 ||
    ((fun x n y => decide (x+n ≤ y)) <$> a.offset <*> a.size <*> b.offset).getD false ||
    ((fun x n y => decide (x+n ≤ y)) <$> b.offset <*> b.size <*> a.offset).getD false)

def Backing.splitApart (a b : Backing) : Bool := a.splits.apart b.splits

def Backing.apartByLoan (d : Proc) (x y : Backing) : Bool :=
  match x.root, y.root with
  | .formal a, .formal b => ByteRanges.separateArgs d a b || ByteRanges.separateArgs d b a
  | _, _ => false

inductive Separation where
  | proved
  | guard (left right : Nat)
  | unknown
  deriving BEq, Inhabited, Repr

structure Window where
  slot : Nat
  range : Option CallWindow := none

private def Backing.project (b : Backing) (p : CheckedProc) (pc : Nat) : Option CallWindow → Backing
  | none => b
  | some w => b.subrange (word? p pc w.start) (word? p pc w.count)

/-- Read/write byte inputs are separated only under an admitted loan frame.
    Two readonly inputs can alias. For unresolved byte roots the target can
    test the actual view ranges before entering its optimized schedule. -/
def Backings.windowSeparationAt (b : Backings p) (pc : Nat)
    (admittedByteLoans : Bool) (left right : Window) : Separation := Id.run do
  let slots := p.decl.slots.toArray
  let byteViews := slots[left.slot]!.ty.isByteView && slots[right.slot]!.ty.isByteView
  let relative := windowsApart left.range right.range
  if left.slot == right.slot && relative then return .proved
  if let some x := b.at? pc left.slot then
    if let some y := b.at? pc right.slot then
      if x.root == y.root && x.offset.isSome && x.offset == y.offset && relative then return .proved
      if (x.project p pc left.range).apart (y.project p pc right.range) then return .proved
      if byteViews && admittedByteLoans && x.apartByLoan p.decl y then return .proved
  if left.slot != right.slot && byteViews then return .guard left.slot right.slot
  return .unknown

def Backings.separationAt (b : Backings p) (pc : Nat)
    (admittedByteLoans : Bool) (left right : Nat) : Separation :=
  b.windowSeparationAt pc admittedByteLoans ⟨left,none⟩ ⟨right,none⟩

end Vive.Core.Loops
