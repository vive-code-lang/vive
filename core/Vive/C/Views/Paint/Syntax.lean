-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Scalar.Ordered.Span.Formula
import Vive.C.Reader

/-! Read the contiguous byte-fill fast path, including its count,
    extent check, casts and final counter update. The two checks
    obtain space either from the terminal index or the span helper. -/
namespace Vive.C.Views.Paint
open Scalar (Expr Place)
open Counted (operand)
open Read (skip arg object target)

inductive Bounds where
  | terminal | span
  deriving Repr, DecidableEq

structure Plan where
  minimum : UInt64
  maximum : UInt64
  index : Place
  limit : Expr
  view : Place
  bounds : Bounds
  color : Expr
  exit : String
  fallback : String
  expected : Option UInt64
  deriving Repr, DecidableEq

def extent (p : Place) := operand (.field p "len")
def spanTest (hi : Expr) (view : Place) := Expr.binary .le hi (.binary .div (extent view) (Counted.constant 1))
def fitsByte (x : Expr) := Expr.binary .le x (.literal .int 255)
def Plan.measure (p : Plan) := Scalar.Ordered.distance p.limit (operand p.index)

private def space (index : Place) (limit : Expr) : Read (Place × Bounds) := do
  if ← Read.accept "vv_rt_loop_span(laps," then
    let .field view "len" ← object | failure
    skip ", 1,"
    guard ((← object) == index)
    skip ", false, UINT64_C(1), false, UINT64_C(0), false, UINT64_C(1))"
    return (view,.span)
  let e ← Scalar.Parser.expression {}
  let .binary .le _ (.binary .div (.load (.outer (.field view "len"))) _) := e | failure
  guard (e == spanTest limit view)
  return (view,.terminal)

private def destination (view index : Place) : Read Unit := do
  skip ") { memset(((uint8_t *)"
  guard ((← Read.load) == .field view "data")
  skip "+ (size_t)"
  guard ((← object) == index)

private def update (index : Place) : Read String := do
  skip ", bytes);"
  guard ((← object) == index)
  let exit ← target "+= laps * UINT64_C(1);"
  skip "} } }"
  return exit

private def write (view index : Place) : Read (Expr × String) := do
  let test_ ← arg ") { const size_t bytes = (size_t)(laps * 1); if ("
  destination view index
  let color ← arg "), (int)"
  guard (test_ == fitsByte color)
  return (color,← update index)

private def hint : Read (Expr × UInt64) := fun ts => do
  let (.binary .eq val (.literal .u64 n),.symbol "&&" :: rest) ← Scalar.Parser.read (.tokens 2 1 ts) {} 4 ts | none
  guard (0 ≤ n ∧ n < 2^64)
  return ((val,n.toNat.toUInt64),rest)

private def range : Read (UInt64 × UInt64 × Place × Expr) := fun ts => do
  let (count,lo,hi,.symbol "&&" :: rest) ← Ordered.limits ts | none
  let .cond (.binary .gt limit (.load (.outer index))) .. := count | none
  guard (count = Scalar.Ordered.distance limit (operand index))
  return ((lo,hi,index,limit),rest)

def parse : Read Plan := do
  let some rest := Scalar.Ordered.preamble (← get) | failure
  set rest
  let h ← optional hint
  let (lo,hi,index,limit) ← range
  let (view,bounds) ← space index limit
  let (color,exit) ← write view index
  guard (h.all (·.1 == color))
  return ⟨lo,hi,index,limit,view,bounds,color,exit,← Read.label,h.map Prod.snd⟩

end Vive.C.Views.Paint
