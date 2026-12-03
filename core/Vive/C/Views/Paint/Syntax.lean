-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Scalar.Ordered.Span.Formula
import Vive.C.Scalar.Header.Tokens

/-! Read the contiguous byte-fill fast path, including its count,
    extent check, casts and final counter update. The two checks
    obtain space either from the terminal index or the span helper. -/
namespace Vive.C.Views.Paint
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

open Scalar.Parser (expression object jump)
open Scalar.Header (consume)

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

private def space (index : Place) (limit : Expr) (ts : Tokens) : Option (Place × Bounds × Tokens) := do
  if let some rest := consume "vv_loop_span(laps," ts then
    let (.outer (.field view "len"),tail) ← object {} rest | none
    let rest ← consume ", 1," tail
    let (.outer pos,rest) ← object {} rest | none
    guard (pos = index)
    let rest ← consume ", false, UINT64_C(1), false, UINT64_C(0), false, UINT64_C(1))" rest
    return (view,.span,rest)
  let (e,tail) ← expression {} ts
  let .binary .le _ (.binary .div (.load (.outer (.field view "len"))) _) := e | none
  guard (e = spanTest limit view)
  return (view,.terminal,tail)

private def destination (view index : Place) (ts : Tokens) : Option Tokens := do
  let rest ← consume ") { memset(((uint8_t *)" ts
  let (.load (.outer (.field data "data")),rest) ← Scalar.Parser.head (2*rest.length+1) {} rest | none
  let rest ← consume "+ (size_t)" rest
  let (.outer first,rest) ← object {} rest | none
  guard (data = view ∧ first = index)
  consume "), (int)" rest

private def update (index : Place) (ts : Tokens) : Option (String × Tokens) := do
  let rest ← consume ", bytes);" ts
  let (.outer target,rest) ← object {} rest | none
  guard (target = index)
  let rest ← consume "+= laps * UINT64_C(1);" rest
  let (label,rest) ← jump rest
  return (label,← consume "} } }" rest)

private def write (view index : Place) (ts : Tokens) : Option (Expr × String × Tokens) := do
  let ts ← consume ") { const size_t bytes = (size_t)(laps * 1); if (" ts
  let (test_,rest) ← expression {} ts
  let rest ← destination view index rest
  let (color,rest) ← expression {} rest
  guard (test_ = fitsByte color)
  let (label,rest) ← update index rest
  return (color,label,rest)

private def hint (ts : Tokens) : Option (Expr × UInt64 × Tokens) := do
  let (.binary .eq val (.literal .u64 n),.symbol "&&" :: rest) ← Scalar.Parser.read (2*ts.length+1) {} 4 ts | none
  guard (0 ≤ n ∧ n < 2^64)
  return (val,n.toNat.toUInt64,rest)

private def range (ts : Tokens) : Option (UInt64 × UInt64 × Place × Expr × Tokens) := do
  let (count,lo,hi,.symbol "&&" :: rest) ← Ordered.limits ts | none
  let .cond (.binary .gt limit (.load (.outer index))) .. := count | none
  guard (count = Scalar.Ordered.distance limit (operand index))
  return (lo,hi,index,limit,rest)

def parse (tokens : Tokens) : Option (Plan × Tokens) := do
  let ts ← Ordered.start tokens
  let h := hint ts
  let (lo,hi,index,limit,rest) ← range ((h.map (·.2.2)).getD ts)
  let (view,producer,rest) ← space index limit rest
  let (color,exit,rest) ← write view index rest
  let .name fallback :: .symbol ":" :: _ := rest | none
  guard (h.all (fun item => item.1 = color))
  return (⟨lo,hi,index,limit,view,producer,color,exit,fallback,h.map (·.2.1)⟩,rest)

end Vive.C.Views.Paint
