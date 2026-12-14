-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Views.Reader

/-! The count and both span tests must refer to the same cursors
    that form the helper pointers and are updated before resumption.
    A complete copy publishes its final destination byte and exits.
    A partial copy enters the residual lane at the parsed goto target. -/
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
  terminal? : Option (Place × String)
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

def offset (down : Bool) (p : Place) (count : String) : Expr :=
  if down then
    let k := Expr.binary .sub (operand (.name count)) (.literal .int 1)
    .binary .sub (.binary .sub (operand p) (constant 1)) (.binary .mul k (.literal .int 1))
  else operand p

private def pointer (view pos : Place) (down : Bool) (count : String) : Read Unit := do
  guard ((← load) == .field view "data")
  Read.expect "+ (size_t)" (offset down pos count)
  skip ")"

private def copied : Read Bool := do
  skip ") {"
  if ← Read.accept "if (laps > 1) { const uint64_t skip = laps - 1;" then
    skip "const size_t bytes = (size_t)(skip * 1);"
    return false
  skip "const size_t bytes = (size_t)(laps * 1);"
  return true

private def helper (view read write : Place) (down : Bool) (count : String) : Read Unit := do
  skip "vv_copy_ordered(((uint8_t *)"
  pointer view write down count
  skip ", ((const uint8_t *)"
  pointer view read down count
  if down then skip ", bytes, 1, true);" else skip ", bytes, 1, false);"

private def last (view write : Place) (down : Bool) : Read Place := do
  skip "const uint64_t tail = (uint64_t)(((uint8_t *)"
  pointer view write down "laps"
  unless down do skip "+ (bytes - 1)"
  skip ")[0];"
  let sample ← load
  skip "= tail;"
  return sample

private def bump (p : Place) (down : Bool) (count : String) : Read Unit := do
  guard ((← load) == p)
  if down then skip "-=" else skip "+="
  guard ((← Read.named) == count)
  skip "* UINT64_C(1);"

private def limit : Read (Place × UInt64) := do
  skip "{ uint64_t laps; if (vv_loop_count("
  let laps ← load
  skip ", UINT64_C(0), true, UINT64_C(1), false, UINT64_C(0), VV_LOOP_NE, false, &laps) && laps >="
  return (laps,← Ordered.constant)

private def copy (view read write : Place) (down : Bool) : Read (String × Option Place) := do
  let all ← copied
  let count := if all then "laps" else "skip"
  helper view read write down count
  if all then return (count,some (← last view write down))
  return (count,none)

private def ending (laps read write : Place) (down : Bool) (count : String) : Read String := do
  bump laps true count
  bump write down count
  bump read down count
  let next ← Scalar.Parser.jump
  if count == "laps" then skip "}}" else skip "}}}"
  return next

private def resume (view read write laps : Place) (down : Bool) (min : UInt64) : Read Plan := do
  let (count,sample) ← copy view read write down
  let next ← ending laps read write down count
  let fallback ← Read.label
  let some prev := sample | return ⟨view,read,write,laps,down,min,next,fallback,none⟩
  -- The prefix has an inner laps > 1 check. A complete copy must
  -- establish the same bound before it reads the last byte.
  guard (min > 1)
  let some (.branch _ _ body,_) := Counted.Statement.parse ((← get).drop 2) | failure
  return ⟨view,read,write,laps,down,min,body,fallback,some (prev,next)⟩

def parse : Read Plan := do
  let (laps,min) ← limit
  let (view,read,down) ← span
  let (v,write,rev) ← span
  guard (v == view && rev == down)
  resume view read write laps down min

end Vive.C.Views.Relocate
