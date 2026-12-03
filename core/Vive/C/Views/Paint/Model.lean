-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Syntax

/-! The guarded fill captures its descriptor, extent and byte before
    writing. Its terminal index is computed with unsigned addition. -/
namespace Vive.C.Views.Paint
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

def Bounds.test (mode : Bounds) (start stop count length : UInt64) : Bool :=
  match mode with
  | .terminal => stop ≤ length/1
  | .span => (Scalar.Ordered.Span.contiguous count length start).accepts

structure Job where
  plan : Plan
  target : Descriptor
  color : UInt64
  start : UInt64
  count : UInt64

def Job.stop (j : Job) := j.start + j.count

def Plan.wanted (t : Plan) (get : Scalar.Lookup) : Option Bool := do
  match t.expected with
  | none => return true
  | some n => return (← value get t.color) == n

def Plan.open? (t : Plan) (vars : Vars) (s : Slots) : Option (Option Job) := do
  let get := lookup vars s
  if !(← t.wanted get) then return none
  let count ← value get t.measure
  if count < t.minimum || t.maximum < count then return none
  let index ← value get (operand t.index)
  let limit ← value get t.limit
  let target ← getView vars s t.view true
  if !t.bounds.test index limit count target.len then return none
  let color ← value get t.color
  if 255 < color then return none
  return some ⟨t,target,color,index,count⟩

def Job.write (j : Job) (m : Heap) (index : UInt64) := j.target.store? m index j.color.toUInt8

def Job.publish (j : Job) (vars : Vars) (s : Slots) := putWord vars s j.plan.index j.stop

/-- Addresses affected by the C library call, relative to the
    descriptor's pointer. Apply the same byte at each element. -/
def Job.prefix (j : Job) (m : Heap) : Nat → Option Heap
  | 0 => some m
  | n+1 => (j.prefix m n).bind fun before => j.write before (j.start+n.toUInt64)

def Job.memset (j : Job) (m : Heap) := j.prefix m j.count.toNat

end Vive.C.Views.Paint
