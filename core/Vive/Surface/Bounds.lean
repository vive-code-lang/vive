-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic
import Vive.Core.IR.Comparison

namespace Vive.Surface
open Vive.Core.IR

def wordMax : Nat := 2^64-1

structure Interval where
  lower : Nat := 0
  upper : Nat := wordMax
  deriving Inhabited

/-- `available` bounds the product. If it was formed as `ceiling - base`, adding
    `base` to the product also fits that ceiling. All operands name value snapshots. -/
structure Capacity where
  available : Nat
  base : Option (String × Nat) := none
  deriving Inhabited

structure Quotient where
  divisor : String
  capacity : Capacity
  deriving Inhabited

structure Bounds where
  ranges : Std.HashMap String Interval := {}
  ordered : Std.HashSet (String × String) := {}
  products : Std.HashMap (String × String) Capacity := {}
  mutableProducts : Std.HashMap (String × String) Capacity := {}
  deriving Inhabited

private def Bounds.meet (b : Bounds) (name : Option String) (low high : Nat) : Bounds := Id.run do
  let some n := name | return b
  let old := b.ranges.getD n {}
  if low ≤ old.lower && old.upper ≤ high then return b
  return {b with ranges := b.ranges.insert n ⟨max old.lower low,min old.upper high⟩}

/-- Surface comparisons select an ordinary Core comparator, operand order, and pair
    of successors. Use Core's signedness-independent relation on each unsigned edge. -/
structure Comparison where
  op : Cmp
  swapped : Bool := false
  reversed : Bool := false
  deriving Inhabited

def comparison? : String → Option Comparison
  | "==" => some ⟨.eq,false,false⟩ | "!=" => some ⟨.eq,false,true⟩
  | "<" => some ⟨.lt,false,false⟩ | ">" => some ⟨.lt,true,false⟩
  | "<=" => some ⟨.le,false,false⟩ | ">=" => some ⟨.le,true,false⟩
  | _ => none

def Comparison.relation (c : Comparison) (yes : Bool) : WordRelation :=
  let r := c.op.edge (yes != c.reversed)
  if c.swapped then r.flip else r

def Comparison.operands (c : Comparison) (x y : String) : String × String × String :=
  let op := match c.op with | .eq => "eq" | .lt => "lt" | .le => "le"
  if c.swapped then (op,y,x) else (op,x,y)

/-- Attach bounds to stable values on this edge. A following checked subtraction can
    use either the interval endpoints or the relation between the two values. -/
def Bounds.edge (b : Bounds) (r : WordRelation) (x y : Option String) (a c : Interval) : Bounds := Id.run do
  if r == .different then
    let b := if c.upper == 0 then b.meet x 1 wordMax else b
    return if a.upper == 0 then b.meet y 1 wordMax else b
  let b := (b.meet x (r.lowerBound c.lower) (r.upperBound c.upper)).meet y
    (r.flip.lowerBound a.lower) (r.flip.upperBound a.upper)
  let (some u,some v) := (x,y) | return b
  let ordered := if r.impliesLE then b.ordered.insert (u,v) else b.ordered
  return {b with ordered := if r.flip.impliesLE then ordered.insert (v,u) else ordered}

/-- On the taken edge, `count ≤ available / divisor` implies
    `count * divisor ≤ available`. Division reached this edge only after succeeding. -/
def Bounds.withCapacity (b : Bounds) (count divisor : String) (capacity : Capacity) (mutableCount : Bool) : Bounds :=
  let remember := fun (m : Std.HashMap (String × String) Capacity) =>
    (m.insert (count,divisor) capacity).insert (divisor,count) capacity
  if mutableCount then {b with mutableProducts := remember b.mutableProducts}
  else {b with products := remember b.products}

def Bounds.capacity? (b : Bounds) (x y : String) : Option Capacity :=
  b.products[(x,y)]? <|> b.mutableProducts[(x,y)]?

def Bounds.afterWrite (b : Bounds) : Bounds := {b with mutableProducts := {}}

end Vive.Surface
