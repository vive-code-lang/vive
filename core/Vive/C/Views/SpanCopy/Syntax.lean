-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Window

/-! Read a copy that skips a fitted prefix, leaving the final
    complete byte for the scalar body. Its source and destination
    may have different fixed or variable offsets from the cursor. -/
namespace Vive.C.Views.SpanCopy
open Scalar (Place Expr)
open Lanes (Limit word Window)

open Read (skip arg expect)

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

private def pointer (a : Area) (i : Place) : Read Unit := do
  let .binary .add v idx ← arg "" | failure
  guard (v == word (.field a.view "data") && decide (a.atIndex i idx))

def read (w : Window) (offset : Option Limit) : Read Plan := do
  let (target,start) ← Lanes.capacity w.cursor
  let src := Area.mk w.source (offset.getD (.fixed 0))
  let dst := Area.mk target (start.getD (.fixed 0))
  let visible := Read.visible ["lane_count","skip","capacity","available","vv_copy_ordered"]
  guard ([w.cursor,src.view,dst.view].all visible && [w.limit,src.base,dst.base].all (Limit.allowed visible))
  skip "if (lane_count > 1) { const uint64_t skip = lane_count - 1; vv_copy_ordered("
  pointer dst w.cursor
  skip ","
  pointer src w.cursor
  expect ", (size_t)(skip * 1), 1, false);" (word w.cursor)
  skip "+= skip; }"
  return ⟨w,src.base,dst,← w.after⟩

end Vive.C.Views.SpanCopy
