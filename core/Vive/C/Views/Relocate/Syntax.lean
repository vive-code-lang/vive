-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax
import Vive.C.Scalar.Header.Tokens

/-! The count and both span tests must refer to the same cursors
    that form the helper pointers and are updated before resumption.
    The residual lane starts at the parsed goto target. -/
namespace Vive.C.Views.Relocate

open Scalar (Expr Place Tokens)
open Scalar.Header (consume)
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

def readPlace (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer x),rest) ← Scalar.Parser.head (2*ts.length+1) {} ts | none
  return (x,rest)

private def limit (ts : Tokens) : Option (Place × UInt64 × Tokens) := do
  let ts ← consume "{ uint64_t laps; if (vv_loop_count(" ts
  let (p,ts) ← readPlace ts
  let ts ← consume ", UINT64_C(0), true, UINT64_C(1), false, UINT64_C(0), VV_LOOP_NE, false, &laps) && laps >= " ts
  let (min,ts) ← Ordered.constant ts
  return (p,min,ts)

private def span (ts : Tokens) : Option (Place × Place × Bool × Tokens) := do
  let ts ← consume "&& vv_loop_span(laps," ts
  let (.field v "len",ts) ← readPlace ts | none
  let (pos,ts) ← readPlace (← consume ", 1," ts)
  let ts ← consume ", false, UINT64_C(1)," ts
  if let some rest := consume "false, UINT64_C(0), false, UINT64_C(1))" ts then
    return (v,pos,false,rest)
  let rest ← consume "true, UINT64_C(1), true, UINT64_C(1))" ts
  return (v,pos,true,rest)

def offset (down : Bool) (p : Place) : Expr :=
  if down then
    let k := Expr.binary .sub (operand (.name "skip")) (.literal .int 1)
    .binary .sub (.binary .sub (operand p) (constant 1)) (.binary .mul k (.literal .int 1))
  else operand p

private def pointer (cast : String) (view pos : Place) (down : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← consume cast ts
  let (v,ts) ← readPlace ts
  guard (v = .field view "data")
  let ts ← consume "+ (size_t)" ts
  let (e,ts) ← Scalar.Parser.expression {} ts
  guard (e = offset down pos)
  consume ")," ts

private def helper (view read write : Place) (down : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← consume ") { if (laps > 1) { const uint64_t skip = laps - 1;" ts
  let ts ← consume "const size_t bytes = (size_t)(skip * 1); vv_copy_ordered(" ts
  let ts ← pointer "((uint8_t *)" view write down ts
  let ts ← pointer "((const uint8_t *)" view read down ts
  consume (if down then "bytes, 1, true);" else "bytes, 1, false);") ts

private def bump (p : Place) (down : Bool) (ts : Tokens) : Option Tokens := do
  let (x,ts) ← readPlace ts
  guard (x = p)
  consume (if down then "-= skip * UINT64_C(1);" else "+= skip * UINT64_C(1);") ts

private def ending (laps read write : Place) (down : Bool) (ts : Tokens) : Option (String × String × Tokens) := do
  let ts ← bump laps true ts
  let ts ← bump write down ts
  let ts ← bump read down ts
  let (body,ts) ← Scalar.Parser.jump ts
  let rest ← consume "}}}" ts
  let .name fallback :: .symbol ":" :: _ := rest | none
  return (body,fallback,rest)

def parse (ts : Tokens) : Option (Plan × Tokens) := do
  let (laps,min,ts) ← limit ts
  let (view,read,down,ts) ← span ts
  let (v,write,rev,ts) ← span ts
  guard (v = view ∧ rev = down)
  let ts ← helper view read write down ts
  let (body,fallback,ts) ← ending laps read write down ts
  return (⟨view,read,write,laps,down,min,body,fallback⟩,ts)

end Vive.C.Views.Relocate
