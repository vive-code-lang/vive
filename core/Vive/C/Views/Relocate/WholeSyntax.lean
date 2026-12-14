-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Syntax

/-! Read the memmove branch and its actual fallback. Every range,
    last-sample expression and cursor update is tied to the same
    operands under the parsed directional guard. -/
namespace Vive.C.Views.Relocate

open Scalar (Expr Place)
open Read (skip arg load target)
open Scalar.Parser (jump)
open Counted (operand constant)

structure Whole extends Plan where
  sample : Place
  exit : String
  deriving Repr, DecidableEq

namespace Whole
def label (l : String) := l ++ "_@move"
def project (p : Whole) := {p.toPlan with fallback := label p.fallback,body := label p.body}
def direct (p : Whole) := p.fallback ++ "_@fallback"
def edges (p : Whole) : Edges := ⟨p.project.fallback,p.direct⟩

def lower (p : Whole) (key : Place) :=
  if p.down then Expr.binary .sub (operand key) (operand p.laps) else operand key

def finalIndex (p : Whole) :=
  if p.down then p.lower p.read else Expr.binary .sub (.binary .add (operand p.read) (operand p.laps)) (.literal .int 1)

def guard_ (t : Whole) : Expr :=
  let n := operand t.laps
  let a := operand t.read
  let b := operand t.write
  let len := operand (.field t.view "len")
  let test := fun x y limit => Expr.andAlso (.andAlso (.andAlso (.binary .ne n (.literal .int 0))
    (.binary .le x y)) (.binary .le y len)) (.binary .le n limit)
  if t.down then test a b a else test b a (.binary .sub len a)

def check (t : Whole) := Expr.binary .eq (operand t.laps) (constant 0)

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

private def resume (exit : String) : Read (Expr × String) := do
  let test_ ← arg "} if ("
  guard ((← target ")") == exit)
  return (test_,← jump)

def parse : Read Whole := do
  let cond_ ← arg "if ("
  let (sample,view,addr) ← readByte
  let (to_,from_,n) ← move view
  let (down,rd,wr,exit) ← ending n
  let (test_,body) ← resume exit
  let t : Whole := ⟨⟨view,rd,wr,n,down,0,body,"",none⟩,sample,exit⟩
  guard (cond_ = t.guard_ ∧ addr = t.finalIndex ∧ from_ = t.lower rd ∧ to_ = t.lower wr ∧ test_ = t.check)
  return t

end Whole

end Vive.C.Views.Relocate
