-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Views.Reader

/-! The count and both span tests must refer to the same cursors
    that form the helper pointers and are updated before resumption.
    The residual lane starts at the parsed goto target. -/
namespace Vive.C.Views.Relocate

open Scalar (Expr Place)
open Read (skip load)
open Counted (operand constant)

structure Plan where
  view : Place
  read : Place
  write : Place
  laps : Place
  down : Bool
  minimum : UInt64
  body : String
  fallback : String
  deriving Repr, DecidableEq

private def span : Read (Place × Place × Bool) := do
  skip "&& vv_loop_span(laps,"
  let .field v "len" ← load | failure
  skip ", 1,"
  let pos ← load
  skip ", false, UINT64_C(1),"
  if ← Read.accept "false, UINT64_C(0), false, UINT64_C(1))" then return (v,pos,false)
  skip "true, UINT64_C(1), true, UINT64_C(1))"
  return (v,pos,true)

def offset (down : Bool) (p : Place) : Expr :=
  if down then
    let k := Expr.binary .sub (operand (.name "skip")) (.literal .int 1)
    .binary .sub (.binary .sub (operand p) (constant 1)) (.binary .mul k (.literal .int 1))
  else operand p

private def pointer (view pos : Place) (down : Bool) : Read Unit := do
  guard ((← load) == .field view "data")
  Read.expect "+ (size_t)" (offset down pos)
  skip "),"

private def helper (view read write : Place) (down : Bool) : Read Unit := do
  skip ") { if (laps > 1) { const uint64_t skip = laps - 1;"
  skip "const size_t bytes = (size_t)(skip * 1); vv_copy_ordered(((uint8_t *)"
  pointer view write down
  skip "((const uint8_t *)"
  pointer view read down
  if down then skip "bytes, 1, true);" else skip "bytes, 1, false);"

private def bump (p : Place) (down : Bool) : Read Unit := do
  guard ((← load) == p)
  if down then skip "-= skip * UINT64_C(1);" else skip "+= skip * UINT64_C(1);"

private def limit : Read (Place × UInt64) := do
  skip "{ uint64_t laps; if (vv_loop_count("
  let laps ← load
  skip ", UINT64_C(0), true, UINT64_C(1), false, UINT64_C(0), VV_LOOP_NE, false, &laps) && laps >="
  return (laps,← Ordered.constant)

private def ending (laps read write : Place) (down : Bool) : Read String := do
  bump laps true
  bump write down
  bump read down
  let body ← Scalar.Parser.jump
  skip "}}}"
  return body

def parse : Read Plan := do
  let (laps,min) ← limit
  let (view,read,down) ← span
  let (v,write,rev) ← span
  guard (v == view && rev == down)
  helper view read write down
  let body ← ending laps read write down
  return ⟨view,read,write,laps,down,min,body,← Read.label⟩

end Vive.C.Views.Relocate
