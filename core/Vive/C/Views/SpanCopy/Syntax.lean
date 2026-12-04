-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Window

/-! Read a copy that skips a fitted prefix, leaving the final
    complete byte for the scalar body. Its source and destination
    may have different fixed or variable offsets from the cursor. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

open Scalar.Header (consume)
open Scalar.Parser (expression)
structure Area where
  view : Place
  base : Limit
  deriving DecidableEq, Repr

structure Plan where
  window : Window
  start : Limit
  target : Area
  fallback : String
  deriving DecidableEq, Repr

abbrev Plan.source (p : Plan) : Area := ⟨p.window.source,p.start⟩

abbrev shift (base i : Expr) := Expr.binary .add base i

abbrev Area.atIndex (a : Area) (cursor : Place) (e : Expr) :=
  (a.base = .fixed 0 ∧ e = word cursor) ∨
  e = shift a.base.expr (word cursor) ∨ e = shift (word cursor) a.base.expr

def length (view : Place) := Expr.cast .u64 (word (.field view "len"))

/-- Both variable and constant offsets are subtracted before
    subtracting the cursor. Each subtraction has its own guard. -/
def reduced (view : Place) (x y : Expr) :=
  let n := length view
  let gap := Expr.binary .sub n x
  Expr.cond (.andAlso (.binary .lt x n) (.binary .lt y gap)) (.binary .sub gap y) (.literal .int 0)

private def area : Expr → Option Area
  | .cast .u64 (.load (.outer (.field v "len"))) => some ⟨v,.fixed 0⟩
  | t@(.cond (.andAlso (.binary .lt x (.cast .u64 (.load (.outer (.field v "len"))))) (.binary .lt y _)) ..) => do
    guard (t == reduced v x y)
    if y == number 0 then return ⟨v,← Limit.read x⟩
    guard (x == number 0)
    return ⟨v,← Limit.read y⟩
  | _ => none

private def check (c : Place) (ts : Tokens) : Option (Area × Tokens) := do
  let (e,ts) ← expression {} (← consume "{ const uint64_t capacity =" ts)
  let v ← area e
  let ts ← consume "; const uint64_t available =" ts
  let next ← Lanes.expected (Lanes.remaining (word c) (word (.name "capacity"))) ts
  return (v,← consume "; if (lane_count > available) lane_count = available; }" next)

private def pointer (a : Area) (i : Place) (ts : Tokens) : Option Tokens := do
  let (.binary .add v idx,rest) ← expression {} ts | none
  guard (v == word (.field a.view "data") && decide (a.atIndex i idx))
  return rest

private def invoke (src dst : Area) (i : Place) (ts : Tokens) : Option Tokens := do
  let ts ← consume "if (lane_count > 1) { const uint64_t skip = lane_count - 1; vv_copy_ordered(" ts
  let ts ← pointer dst i ts
  let ts ← pointer src i (← consume "," ts)
  let ts ← consume ", (size_t)(skip * 1), 1, false);" ts
  let ts ← Lanes.expected (word i) ts
  consume "+= skip; }" ts

private def named : Place → Bool
  | .name s | .deref (.name s) => !["lane_count","skip","capacity","available","vv_copy_ordered"].contains s
  | _ => false

private def valid : Limit → Bool
  | .fixed _ => true
  | .arg p => named p

def read (ts : Tokens) : Option (Plan × Tokens) := do
  let (threshold,i,bound,ts) ← Lanes.opening ts
  let (src,ts) ← check i (← consume ";" ts)
  let (dst,ts) ← check i ts
  guard ([i,src.view,dst.view].all named && [bound,src.base,dst.base].all valid)
  let w := Window.mk threshold i bound src.view
  let rest ← w.after (← invoke src dst i ts)
  let .name fallback :: .symbol ":" :: _ := rest | none
  return (⟨w,src.base,dst,fallback⟩,rest)

end Vive.C.Views.SpanCopy
