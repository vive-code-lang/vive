-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface

def wordMax : Nat := 2^64-1

structure Interval where
  lower : Nat := 0
  upper : Nat := wordMax
  deriving Inhabited

structure Bounds where
  ranges : Std.HashMap String Interval := {}
  ordered : Std.HashSet (String × String) := {}
  deriving Inhabited

private def Bounds.meet (b : Bounds) (name : Option String) (low high : Nat) : Bounds := Id.run do
  let some n := name | return b
  let old := b.ranges.getD n {}
  if low ≤ old.lower && old.upper ≤ high then return b
  return {b with ranges := b.ranges.insert n ⟨max old.lower low,min old.upper high⟩}

/-- Attach bounds to stable source values on one comparison edge. Keep the operand
    relation as well as each endpoint so a following checked subtraction can reuse it. -/
def Bounds.edge (b : Bounds) (op : String) (truth : Bool) (x y : Option String) (a c : Interval) : Bounds := Id.run do
  let (op,truth) := if op == "!=" then ("==",!truth) else (op,truth)
  if op == "==" then
    if truth then return (b.meet x c.lower c.upper).meet y a.lower a.upper
    let b := if c.upper == 0 then b.meet x 1 wordMax else b
    return if a.upper == 0 then b.meet y 1 wordMax else b
  let forward := (op == "<" || op == "<=") == truth
  let strict := (op == "<" || op == ">") == truth
  let (l,r,lo,hi) := if forward then (x,y,a,c) else (y,x,c,a)
  let delta := if strict then 1 else 0
  let b := (b.meet l 0 (hi.upper-delta)).meet r (lo.lower+delta) wordMax
  if let (some u,some v) := (l,r) then return {b with ordered := b.ordered.insert (u,v)}
  return b

end Vive.Surface
