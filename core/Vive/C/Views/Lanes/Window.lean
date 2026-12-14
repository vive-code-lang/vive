-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Reader

/-! Read the saturating lane-count initialization and the clamp to
    the concrete byte descriptor's length, with its optional size guard. -/
namespace Vive.C.Views.Lanes
open Scalar (Place Expr)
open Read (accept skip arg expect)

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

def Limit.allowed (ok : Place → Bool) : Limit → Bool
  | .fixed _ => true
  | .arg p => ok p

structure Window where
  threshold : Option UInt64
  cursor : Place
  limit : Limit
  source : Place
  deriving DecidableEq, Repr

/-- One ordinary unsigned subtraction guarded by a strict comparison. -/
def remaining (i n : Expr) := Expr.cond (.binary .lt i n) (.binary .sub n i) (.literal .int 0)

private def outer : Read (Option Expr) := do
  if ← accept "{" then return none
  let e ← arg "if ("
  skip ") { {"
  return some e

private def bound (lo hi : Expr) : Option Expr → Option (Option UInt64)
  | none => some none
  | some e => do
    let .andAlso _ (.binary .ge _ (.literal .u64 n)) := e | none
    let min_ := n.toNat.toUInt64
    guard (e == .andAlso (.binary .lt lo hi) (.binary .ge (.binary .sub hi lo) (number min_)))
    return some min_

/-- Each subtraction from the descriptor length has its own guard. -/
private def reduced (view : Place) (x y : Expr) :=
  let n := Expr.cast .u64 (word (.field view "len"))
  let gap := Expr.binary .sub n x
  Expr.cond (.andAlso (.binary .lt x n) (.binary .lt y gap)) (.binary .sub gap y) (.literal .int 0)

/-- Retain even a zero offset when the C formula subtracts it.
    Only a span copy can use the reduced length. -/
private def extent : Expr → Option (Place × Option Limit)
  | .cast .u64 (.load (.outer (.field v "len"))) => some (v,none)
  | t@(.cond (.andAlso (.binary .lt x (.cast .u64 (.load (.outer (.field v "len"))))) (.binary .lt y _)) ..) => do
    guard (t == reduced v x y)
    if y == number 0 then return (v,some (← Limit.read x))
    guard (x == number 0)
    return (v,some (← Limit.read y))
  | _ => none

def capacity (i : Place) : Read (Place × Option Limit) := do
  let some area := extent (← arg "{ const uint64_t capacity =") | failure
  expect "; const uint64_t available =" (remaining (word i) (word (.name "capacity")))
  skip "; if (lane_count > available) lane_count = available; }"
  return area

/-- The common lane-count initialization and first descriptor clamp. -/
def window : Read (Window × Option Limit) := do
  let guard_ ← outer
  let e ← arg "uint64_t lane_count ="
  let .cond (.binary .lt (.load (.outer c)) hi) .. := e | failure
  guard (e == remaining (word c) hi)
  let some threshold := bound (word c) hi guard_ | failure
  let some limit := Limit.read hi | failure
  skip ";"
  let (src,offset) ← capacity c
  return (⟨threshold,c,limit,src⟩,offset)

def Window.after (w : Window) : Read String := do
  if w.threshold.isSome then skip "} }" else skip "}"
  Read.label

def Window.test (w : Window) (i lim : UInt64) := w.threshold.all fun x => i < lim && lim-i ≥ x

def difference (i lim : UInt64) : UInt64 := if i < lim then lim-i else 0

def Window.count (w : Window) (i lim len : UInt64) :=
  if w.test i lim then min (difference i lim) (difference i len) else 0

end Vive.C.Views.Lanes
