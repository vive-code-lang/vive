-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Scan.Syntax

/-! A byte comparison captures both pointers and a common extent.
    The sign of memcmp is the unsigned order at the first different
    byte. Equal prefixes return zero. -/
namespace Vive.C.Views.Scan
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

structure Job where
  plan : Plan
  first : UInt64
  stop : UInt64
  left : Descriptor
  right : Descriptor

def Plan.open? (p : Plan) (vars : Vars) (s : Slots) : Option (Option Job) := do
  let stop ← value (lookup vars s) p.limit
  let pos ← value (lookup vars s) (operand p.region.index)
  unless pos < stop do return none
  let left ← getView vars s p.region.left
  unless stop ≤ left.len do return none
  let right ← getView vars s p.region.right
  unless stop ≤ right.len do return none
  return some ⟨p,pos,stop,left,right⟩

def order (a b : UInt8) := if a = b then Ordering.eq else if a < b then .lt else .gt

def Job.pair (j : Job) (m : Heap) (i : UInt64) : Option (UInt8 × UInt8) := do
  return (← j.left.load? m i,← j.right.load? m i)

def Job.prefix (j : Job) (m : Heap) (from_ : UInt64) : Nat → Option Ordering
  | 0 => some .eq
  | n+1 => do
    let (a,b) ← j.pair m from_
    if a = b then j.prefix m (from_+1) n else some (order a b)

def Job.memcmp (j : Job) (m : Heap) := j.prefix m j.first (j.stop.toNat - j.first.toNat)

end Vive.C.Views.Scan
