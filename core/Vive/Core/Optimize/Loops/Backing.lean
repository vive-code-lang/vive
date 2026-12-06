-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.EffectSummary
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

/-- Offsets are relative to the root in its storage units. An unknown offset
    still retains the provenance shared by all incoming paths. -/
structure Backing where
  root : BackingRoot
  offset : Option Nat := some 0
  size : Option Nat := none
  deriving BEq, Inhabited, Repr

private def common (a b : Option Backing) : Option Backing := do
  let a ← a
  let b ← b
  guard (a.root == b.root)
  return ⟨a.root, if a.offset == b.offset then a.offset else none,
    if a.size == b.size then a.size else none⟩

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

private def dependencies (p : CheckedProc) (wanted : Array Nat) : Array Nat := Id.run do
  let mut sources : Array (List Nat) := Array.replicate p.decl.slots.length []
  for ins in p.code do
    if let .step op .. := ins then
      if let some (dst,src) := parent? op then sources := sources.modify dst (src :: ·)
  let mut seen := 0
  let mut pending := wanted.toList
  let mut selected := #[]
  while true do
    let i :: rest := pending | break
    pending := rest
    unless seen.testBit i do
      seen := seen ||| (1 <<< i)
      selected := selected.push i
      pending := sources[i]! ++ pending
  return selected

private def word? (p : CheckedProc) (pc : Nat) : Arg → Option Nat
  | .lit w => some w.toNat
  | .reg i => match p.graph.valueAt? pc i with | some (.literal w) => some w.toNat | _ => none

private def entry (p : CheckedProc) (slots : Array Slot) (i : Nat) : Option Backing := do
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

private def generated? (p : CheckedProc) (slots : Array Slot) (pc : Nat)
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

/-- Solve only the requested places and the places from which their windows
    can be derived. Each join can lose an exact offset, extent, or root once.
    A failed preflight preserves the original row, even if the callee's
    ordinary refusal replaces a descriptor at the very same destination. -/
def _root_.Vive.Core.EffectPlan.backings (effects : EffectPlan) (p : CheckedProc) (wanted : Array Nat) : Backings p := Id.run do
  let slots := p.decl.slots.toArray
  let cursor := effects.atProc p
  let selected := dependencies p wanted
  let mut indices : Array (Option Nat) := Array.replicate slots.size none
  for (i,j) in selected.toList.zipIdx do indices := indices.set! i (some j)
  let mut rows : Array (Option Row) := Array.replicate p.code.size none
  if p.code.isEmpty || selected.isEmpty then return ⟨indices,rows⟩
  rows := rows.set! 0 (some (selected.map (entry p slots)))
  let mut work := [0]
  while true do
    let pc :: rest := work | break
    work := rest
    let incoming := rows[pc]!.get!
    let ins := p.code[pc]!
    let get := fun i => indices[i]!.bind fun j => incoming[j]!
    for (dst,exit) in SSA.successors ins do
      let mut out := incoming
      if let .step op .. := ins then
        let changed := cursor.onOp op exit
        if changed.external then out := Array.replicate selected.size none
        else if changed.descriptors != 0 then
          out := incoming.mapIdx fun j value => if changed.descriptors.testBit selected[j]! then none else value
        if exit == .success then
          if let some (home,view) := generated? p slots pc get op then
            if let some j := indices[home]! then out := out.set! j (some view)
      let merged := (rows[dst]!).elim out fun old => old.zipWith common out
      if rows[dst]! != some merged then
        rows := rows.set! dst (some merged)
        work := dst :: work
  return ⟨indices,rows⟩

def Backing.apart (a b : Backing) : Bool :=
  a.root == b.root && (a.size == some 0 || b.size == some 0 ||
    ((fun x n y => decide (x+n ≤ y)) <$> a.offset <*> a.size <*> b.offset).getD false ||
    ((fun x n y => decide (x+n ≤ y)) <$> b.offset <*> b.size <*> a.offset).getD false)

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
