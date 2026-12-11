-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Window

/-! Read a copy that skips a fitted prefix, leaving the final
    complete byte for the scalar body. Its source and destination
    may have different fixed or variable offsets from the cursor. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr Tokens)
open Lanes (Limit word Window)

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

def read (w : Window) (offset : Option Limit) (ts : Tokens) : Option (Plan × Tokens) := do
  let (target,start,ts) ← Lanes.capacity w.cursor ts
  let src := Area.mk w.source (offset.getD (.fixed 0))
  let dst := Area.mk target (start.getD (.fixed 0))
  guard ([w.cursor,src.view,dst.view].all named && [w.limit,src.base,dst.base].all valid)
  let rest ← w.after (← invoke src dst w.cursor ts)
  let .name fallback :: .symbol ":" :: _ := rest | none
  return (⟨w,src.base,dst,fallback⟩,rest)

end Vive.C.Views.SpanCopy
