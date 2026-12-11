-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask
import Vive.Core.Check.CallAccess
import Vive.Core.SlotTable

/-! A schedule queries storage roots and window separation without
importing the flow analysis that computes the table. -/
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

structure Backings (p : CheckedProc) where
  private indices : Array (Option Nat)
  private rows : Array (Option (Array (Option Backing)))
  /-- Separation reads the very same slot types used to construct the table. -/
  private slots : SlotTable p

def Backings.at? (b : Backings p) (pc slot : Nat) : Option Backing := do
  let row ← (b.rows[pc]?).join
  let j ← (b.indices[slot]?).join
  (row[j]?).join

def Backings.byteViewAt? (b : Backings p) (pc slot : Nat) : Option Backing :=
  if b.slots.val[slot]!.ty.isByteView then b.at? pc slot else none

def Backing.staticWord? (p : CheckedProc) (pc : Nat) : Arg → Option Nat
  | .lit w => some w.toNat
  | .reg i => match p.graph.valueAt? pc i with | some (.literal w) => some w.toNat | _ => none

def Backing.subrange (b : Backing) (start count : Option Nat) : Backing :=
  {b with offset := (· + ·) <$> b.offset <*> start, size := count}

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
  | some w => b.subrange (Backing.staticWord? p pc w.start) (Backing.staticWord? p pc w.count)

/-- Read/write byte inputs are separated only under an admitted loan frame.
    Two readonly inputs can alias. For unresolved byte roots the target can
    test the actual view ranges before entering its optimized schedule. -/
def Backings.windowSeparationAt (b : Backings p) (pc : Nat)
    (admittedByteLoans : Bool) (left right : Window) : Separation := Id.run do
  let slots := b.slots.val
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
