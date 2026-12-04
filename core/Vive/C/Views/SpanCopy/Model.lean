-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.SpanCopy.Syntax
import Vive.C.Views.Worker.Variables

/-! The count fits both windows and the loop stop. The ordered
    helper loads one byte and then stores it before advancing.
    Overlapping windows can therefore see a previous write. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

structure Span where
  data : Descriptor
  offset : UInt64
abbrev Span.pos (r : Span) (i : UInt64) := r.offset+i
def Span.capacity (r : Span) := difference r.offset r.data.len
def Span.available (r : Span) (i : UInt64) := difference i r.capacity

structure Job where
  first : UInt64
  limit : UInt64
  src : Span
  dst : Span

def Job.count (j : Job) := min (min (difference j.first j.limit) (j.src.available j.first)) (j.dst.available j.first)
def Job.skip (j : Job) := j.count.toNat - 1
def Job.index (j : Job) (n : Nat) := j.first+n.toUInt64

def Job.history (j : Job) (heap : Heap) : Nat → Option Heap
  | 0 => some heap
  | k+1 => do
    let prior ← j.history heap k
    let at_ := j.index k
    let x ← j.src.data.load? prior (j.src.pos at_)
    j.dst.data.store? prior (j.dst.pos at_) x

def Area.capture (v : Area) (vars : Vars) (s : Slots) (dst : Bool) : Option Span := do
  return ⟨← getView vars s v.view dst, ← value (lookup vars s) v.base.expr⟩

def Plan.capture (p : Plan) (vars : Vars) (s : Slots) : Option Job := do
  return ⟨← value (lookup vars s) (word p.window.cursor),← value (lookup vars s) p.window.limit.expr,
    ← p.source.capture vars s false,← p.target.capture vars s true⟩

def Job.test (j : Job) (p : Plan) := p.window.test j.first j.limit && j.count > 1

end Vive.C.Views.SpanCopy
