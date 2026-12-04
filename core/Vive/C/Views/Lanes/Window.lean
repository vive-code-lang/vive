-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens
import Vive.C.Scalar.Expressions

/-! Read the saturating lane-count initialization and the clamp to
    the concrete byte descriptor's length, with its optional size guard. -/
namespace Vive.C.Views.Lanes
open Scalar (Place Expr Tokens)
open Scalar.Header (consume)
open Scalar.Parser (expression)

abbrev word (p : Place) := Expr.load (.outer p)
abbrev number (n : UInt64) := Expr.literal .u64 n.toNat

inductive Limit where
  | fixed (n : UInt64)
  | arg (p : Place)
  deriving DecidableEq, Repr

def Limit.expr : Limit → Expr
  | .fixed n => number n
  | .arg p => word p

def Limit.read : Expr → Option Limit
  | .load (.outer p) => some (.arg p)
  | .literal .u64 v => if (v.toNat.toUInt64.toNat : Int) = v then some (.fixed v.toNat.toUInt64) else none
  | _ => none

structure Window where
  threshold : Option UInt64
  cursor : Place
  limit : Limit
  source : Place
  deriving DecidableEq, Repr

/-- One ordinary unsigned subtraction guarded by a strict comparison. -/
def remaining (i n : Expr) := Expr.cond (.binary .lt i n) (.binary .sub n i) (.literal .int 0)

private def outer : Tokens → Option (Option Expr × Tokens)
  | .symbol "{" :: rest => some (none,rest)
  | .name "if" :: .symbol "(" :: ts => do
    let (e,rest) ← expression {} ts
    return (some e,← consume ") { {" rest)
  | _ => none

private def bound (lo hi : Expr) : Option Expr → Option (Option UInt64)
  | none => some none
  | some e => do
    let .andAlso _ (.binary .ge _ (.literal .u64 n)) := e | none
    let min_ := n.toNat.toUInt64
    guard (e == .andAlso (.binary .lt lo hi) (.binary .ge (.binary .sub hi lo) (number min_)))
    return some min_

def expected (want : Expr) (ts : Tokens) : Option Tokens := do
  let (e,rest) ← expression {} ts
  guard (e == want)
  return rest

private def capacity (i : Place) (ts : Tokens) : Option (Place × Tokens) := do
  let rest ← consume "; { const uint64_t capacity =" ts
  let (.cast .u64 (.load (.outer (.field src "len"))),next) ← expression {} rest | none
  let next ← consume "; const uint64_t available =" next
  let next ← expected (remaining (word i) (word (.name "capacity"))) next
  return (src,← consume "; if (lane_count > available) lane_count = available; }" next)

def opening (ts : Tokens) : Option (Option UInt64 × Place × Limit × Tokens) := do
  let (guard_,ts) ← outer ts
  let (e,tail) ← expression {} (← consume "uint64_t lane_count =" ts)
  let .cond (.binary .lt (.load (.outer c)) hi) .. := e | none
  guard (e == remaining (word c) hi)
  let limit ← bound (word c) hi guard_
  return (limit,c,← Limit.read hi,tail)

def window (ts : Tokens) : Option (Window × Tokens) := do
  let (limit,c,hi,tail) ← opening ts
  let (src,rest) ← capacity c tail
  return (⟨limit,c,hi,src⟩,rest)

def Window.after (w : Window) (ts : Tokens) := consume (if w.threshold.isSome then "} }" else "}") ts

def Window.test (w : Window) (i lim : UInt64) := w.threshold.all fun x => i < lim && lim-i ≥ x

def difference (i lim : UInt64) : UInt64 := if i < lim then lim-i else 0

def Window.count (w : Window) (i lim len : UInt64) :=
  if w.test i lim then min (difference i lim) (difference i len) else 0

end Vive.C.Views.Lanes
