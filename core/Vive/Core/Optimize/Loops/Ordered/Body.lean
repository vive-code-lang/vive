-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Iteration

/-! An ordered body can cache scalar expressions or replace a contiguous transfer. -/
namespace Vive.Core.Loops.Motion

inductive Operand where
  | entry (arg : Arg)
  | temp (index : Nat)
  deriving BEq, Repr, Inhabited

inductive Init where
  | binary (op : Bin) (left right : Operand)
  | zeros (side : BitEnd) (value : Operand)
  | select (cmp : Cmp) (left right yes no : Operand)
  | linear (base : Arg) (scale offset : UInt64)
  deriving Repr, Inhabited

/-- Scratch state is private. The checked destination is assigned only on
    reaching its original PC, so a side exit observes the original prefix. -/
structure Item where
  pc : Nat
  dst : Nat
  init : Init
  delta : UInt64
  deriving Repr, Inhabited

structure Plan where
  items : Array Item := #[]
  positions : Std.HashMap Nat Nat := {}
  deriving Inhabited

def Operand.eval (input : Arg → UInt64) (scratch : Array UInt64) : Operand → UInt64
  | .entry a => input a
  | .temp i => scratch[i]!

def Init.eval (input : Arg → UInt64) (scratch : Array UInt64) : Init → UInt64
  | .binary op x y => op.eval (x.eval input scratch) (y.eval input scratch)
  | .zeros side x => side.count (x.eval input scratch)
  | .select cmp a b yes no => (if cmp.eval (a.eval input scratch) (b.eval input scratch) then yes else no).eval input scratch
  | .linear base scale offset => scale * input base + offset

def Plan.initialize (p : Plan) (input : Arg → UInt64) :=
  p.items.foldl (fun s item => s.push (item.init.eval input s)) #[]

def Plan.at? (plan : Plan) (pc : Nat) : Option (Nat × Item) := do
  let i ← plan.positions[pc]?
  return (i,plan.items[i]!)

/-- A pure entry comparison can guard scratch initialization directly. For
    other control flow the lowerer executes the first original lap and starts
    cached execution only upon a backedge. -/
def entryBody? (p : CheckedProc) (region : Region) : Option Nat := do
  let .step (.cmp ..) yes no := p.code[region.header]! | none
  let taken := region.contains yes
  guard (taken != region.contains no)
  return if taken then yes else no

end Vive.Core.Loops.Motion

namespace Vive.Core.Loops.Ordered

inductive FillInput where
  | byte (value : Arg)
  | field (layout : ByteLayout) (value : Arg)
  deriving BEq, Inhabited

def FillInput.patternBytes := 16
def FillInput.copiesPerBlock := 8
def FillInput.blockBytes := patternBytes * copiesPerBlock

inductive Transfer where
  | copy (source : Span)
  | fill (input : FillInput)
  deriving Inhabited

inductive Destination where
  | view (span : Span)
  | append (buffer : Nat)
  deriving Inhabited

def Destination.width : Destination → Nat
  | .view s => s.width
  | .append _ => 1

inductive Remainder where
  | lastLap
  | done
  | lastOffset (slots zero : List Nat)
  | copied (layout : ByteLayout) (slots : List Nat)
  deriving BEq, Inhabited

/-- A contiguous copy leaves its final loaded value at the last destination,
    even when overlapping ranges propagate earlier writes. -/
structure Bulk where
  transfer : Transfer
  destination : Destination
  advances : List (Nat × Int)
  remainder : Remainder
  disjoint : Bool := false
  deriving Inhabited

def Bulk.complete (b : Bulk) : Bool := !(b.remainder matches .lastLap)

/-- Appending uses unused capacity beyond the live extent. Only independent
    allocation origins can discharge its overlap guard statically. -/
def Bulk.appendPair? (b : Bulk) : Option (Nat × Nat) := do
  let .copy source := b.transfer | none
  let .append dest := b.destination | none
  return (source.view,dest)

/-- A load zero-extends the encoded field. Keep its identity through
    a conversion only when every possible loaded value survives. -/
def preservesLoad (layout : ByteLayout) (src : IntRep) (dst : IntDomain) : Bool :=
  let hi : Int := layout.maxValue.toNat
  hi ≤ src.upper && dst.lo ≤ 0 && hi ≤ dst.hi

end Vive.Core.Loops.Ordered
