-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Syntax

/-! Read the memmove branch and its actual fallback. Every range,
    last-sample expression and cursor update is tied to the same
    operands under the parsed directional guard. -/
namespace Vive.C.Views.Relocate

open Scalar (Expr Place Tokens)
open Scalar.Header (consume)
open Scalar.Parser (expression jump)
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

private def condition (ts : Tokens) : Option (Expr × Tokens) := do
  let ts ← consume "if (" ts
  let (cond_,.symbol ")" :: rest) ← expression {} ts | none
  return (cond_,rest)

private def readByte (ts : Tokens) : Option (Place × Place × Expr × Tokens) := do
  let ts ← consume "{" ts
  let (target,.symbol "=" :: ts) ← readPlace ts | none
  let (.field view "data",.symbol "[" :: ts) ← readPlace ts | none
  let (arg,ts) ← expression {} ts
  return (target,view,arg,← consume "];" ts)

private def address (v : Place) (ts : Tokens) : Option (Expr × Tokens) := do
  let (data,.symbol "+" :: ts) ← readPlace ts | none
  guard (data = .field v "data")
  let (offset,.symbol "," :: ts) ← expression {} ts | none
  return (offset,ts)

private def move (v : Place) (ts : Tokens) : Option (Expr × Expr × Place × Tokens) := do
  let ts ← consume "memmove(" ts
  let (to_,ts) ← address v ts
  let (from_,ts) ← address v ts
  let (n,ts) ← readPlace (← consume "(size_t)" ts)
  return (to_,from_,n,← consume ");" ts)

private def update (len : Place) (ts : Tokens) : Option (Bool × Place × Tokens) := do
  let (var,ts) ← readPlace ts
  let (down,ts) ← match consume "-=" ts with
    | some rest => some (true,rest)
    | none => (consume "+=" ts).map (false,·)
  let (n,.symbol ";" :: ts) ← readPlace ts | none
  guard (n = len)
  return (down,var,ts)

private def decodeEnd (n : Place) (ts : Tokens) : Option (Bool × Place × Place × String × Expr × String × Tokens) := do
  let (down,x,ts) ← update n ts
  let (rev,y,ts) ← update n ts
  let (counter,ts) ← readPlace ts
  guard (down = rev ∧ counter = n)
  let (exit,ts) ← jump (← consume "= 0;" ts)
  let (fallback,ts) ← condition (← consume "}" ts)
  let (done,ts) ← jump ts
  guard (done = exit)
  let (body,ts) ← jump ts
  return (down,x,y,exit,fallback,body,ts)

def parse (ts : Tokens) : Option (Whole × Tokens) := do
  let (cond_,ts) ← condition ts
  let (sample,view,addr,ts) ← readByte ts
  let (to_,from_,n,ts) ← move view ts
  let (down,rd,wr,exit,test_,body,ts) ← decodeEnd n ts
  let t : Whole := ⟨⟨view,rd,wr,n,down,0,body,""⟩,sample,exit⟩
  guard (cond_ = t.guard_ ∧ addr = t.finalIndex ∧ from_ = t.lower rd ∧ to_ = t.lower wr ∧ test_ = t.check)
  return (t,ts)

end Whole

end Vive.C.Views.Relocate
