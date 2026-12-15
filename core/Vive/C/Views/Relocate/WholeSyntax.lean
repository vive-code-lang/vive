-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Syntax
import Vive.C.Scalar.WordExpressions
import Vive.Core.IR.Comparison

/-! Read the memmove branch and its actual fallback. Every range,
    last-sample expression and cursor update is tied to the same
    operands under the parsed directional guard. -/
namespace Vive.C.Views.Relocate

open Scalar (Expr Place)
open Read (skip arg load target)
open Counted (operand constant)

/-- Keep the parsed comparison and the edge that exhausts the count. -/
structure Countdown where
  cmp : Core.IR.Cmp
  k : UInt64
  reversed : Bool
  zero : Bool
  edge : cmp.zeroEdge? k reversed = some zero
  deriving Repr, DecidableEq

def Countdown.test (t : Countdown) (n : Place) :=
  let x := operand n
  let y := constant t.k
  if t.reversed then Scalar.WordExpressions.compare t.cmp y x else Scalar.WordExpressions.compare t.cmp x y

def Countdown.order (t : Countdown) (a b : String) := if t.zero then (a,b) else (b,a)

def Countdown.branch (t : Countdown) (n : Place) (exit body : String) : Counted.Statement :=
  let (yes,no) := t.order exit body
  .branch (t.test n) yes no

def Countdown.read? (n : Place) (e : Expr) : Option Countdown := do
  let .binary op x y := e | none
  let cmp ← match op with | .eq => some Core.IR.Cmp.eq | .lt => some Core.IR.Cmp.lt | .le => some Core.IR.Cmp.le | _ => none
  let rev := x != operand n
  let .literal .u64 v := (if rev then x else y) | none
  let k := v.toNat.toUInt64
  match h : cmp.zeroEdge? k rev with
  | none => none
  | some zero =>
    let t : Countdown := ⟨cmp,k,rev,zero,h⟩
    guard (t.test n = e)
    return t

structure Whole extends Plan where
  sample : Place
  exit : String
  countdown : Countdown
  labeledFallback : Bool
  deriving Repr, DecidableEq

namespace Whole

def label (l : String) := l ++ "_@move"
def project (p : Whole) :=
  let copy := if p.labeledFallback then id else label
  {p.toPlan with fallback := copy p.fallback, body := copy p.body}
def direct (p : Whole) := if p.labeledFallback then p.fallback else p.fallback ++ "_@fallback"
def edges (p : Whole) : Edges := ⟨p.project.fallback,p.direct⟩

def lower (p : Whole) (key : Place) :=
  if p.down then Expr.binary .sub (.cast .u64 (operand key)) (operand p.laps) else operand key

def finalIndex (p : Whole) :=
  if p.down then p.lower p.read else Expr.binary .sub (.binary .add (operand p.read) (operand p.laps)) (.literal .int 1)

def guard_ (t : Whole) : Expr :=
  let n := operand t.laps
  let src := t.lower t.read
  let dst := t.lower t.write
  let (a,b) := if t.down then (src,dst) else (dst,src)
  let len := operand (.field t.view "len")
  Expr.andAlso (.andAlso (.andAlso (.binary .ne n (.literal .int 0))
    (.binary .le a b)) (.binary .le b len)) (.binary .le n (.binary .sub len b))

private def address (v : Place) : Read Expr := do
  guard ((← load) == .field v "data")
  let offset ← arg "+"
  skip ","
  return offset

private def update (len : Place) : Read (Bool × Place) := do
  let var ← load
  let down ← Read.accept "-="
  unless down do skip "+="
  guard ((← load) == len)
  skip ";"
  return (down,var)

private def readByte : Read (Place × Place × Expr) := do
  skip ") {"
  let sample ← load
  skip "="
  let .field view "data" ← load | failure
  let addr ← arg "["
  skip "];"
  return (sample,view,addr)

private def move (view : Place) : Read (Expr × Expr × Place) := do
  skip "memmove("
  let to_ ← address view
  let from_ ← address view
  skip "(size_t)"
  let n ← load
  skip ");"
  return (to_,from_,n)

private def ending (n : Place) : Read (Bool × Place × Place × String) := do
  let (down,rd) ← update n
  let (rev,wr) ← update n
  guard (down == rev && (← load) == n)
  return (down,rd,wr,← target "= 0;")

def parse : Read Whole := do
  let cond_ ← arg "if ("
  let (sample,view,addr) ← readByte
  let (to_,from_,n) ← move view
  let (down,rd,wr,exit) ← ending n
  skip "}"
  let (fallback,test_,yes,no) ← Counted.fallback <|> do
    let .branch c yes no ← Counted.Statement.parse | failure
    return ("",c,yes,no)
  let some countdown := Countdown.read? n test_ | failure
  let (stop,body) := countdown.order yes no
  guard (stop = exit)
  let t : Whole := ⟨⟨view,rd,wr,n,down,0,body,fallback,none⟩,sample,exit,countdown,!fallback.isEmpty⟩
  guard (cond_ = t.guard_ ∧ addr = t.finalIndex ∧ from_ = t.lower rd ∧ to_ = t.lower wr)
  return t

end Whole

end Vive.C.Views.Relocate
