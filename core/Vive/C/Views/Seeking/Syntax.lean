-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.C.Views.Lanes.Window

/-! A first-match prelude clamps the search to the visible
    descriptor, then continues with the ordinary loop condition.
    Read either its memchr or its explicit predicate scan. -/
namespace Vive.C.Views.Seeking
open Scalar (Place Expr Tokens)
open Lanes (Limit word number Window difference)

open Scalar.Header (consume)
open Scalar.Parser (expression jump)
open Lanes (expected)

inductive Query where
  | needle
  | while_ (predicate : Expr)
  deriving Repr, DecidableEq

structure Plan where
  view : Place
  cursor : Place
  limit : Limit
  key : Limit
  query : Query
  last : Place
  test : Expr
  yes : String
  no : String
  head : String
  deriving Repr, DecidableEq

def Plan.direct (p : Plan) := p.head ++ "_@fallback"

private def bound (ts : Tokens) : Option (Limit × Place × Place × Tokens) := do
  let (e,rest) ← expression {} (← consume "{ uint64_t end =" ts)
  let limit ← Limit.read e
  let (.load (.outer (.field view "len")),rest) ← expression {} (← consume "; if (end >" rest) | none
  let rest ← expected (word (.field view "len")) (← consume ") end =" rest)
  let (.binary .lt (.load (.outer pos)) (.load (.outer (.name "end"))),tail) ← expression {} (← consume "; if (" rest) | none
  return (limit,view,pos,← consume ") {" tail)

private def pointer (view idx : Place) (ts : Tokens) : Option Tokens := do
  let data := Expr.binary .add (word (.field view "data")) (word idx)
  let ts ← expected data (← consume "const uint8_t *data =" ts)
  let ts ← expected (word idx) (← consume "; const size_t count = (size_t)(end -" ts)
  consume "); size_t n =" ts

private def library (ts : Tokens) : Option (Limit × Query × Tokens) := do
  let (.binary .le arg (.literal .int n),rest) ← expression {} (← consume "count; if (" ts) | none
  guard (n == 255)
  let key ← Limit.read arg
  let rest ← expected arg (← consume ") { if (*data == (uint8_t)" rest)
  let rest ← expected arg (← consume ") n=0; else { const uint8_t *hit = (const uint8_t *)(memchr)(data+1,(int)" rest)
  return (key,.needle,← consume ",count-1); if (hit) n = (size_t)((uintptr_t)hit - (uintptr_t)data); } }" rest)

private def scan (ts : Tokens) : Option (Limit × Query × Tokens) := do
  if let some t := library ts then return t
  let ts ← consume "0; for (; n < count; ++n) { const uint64_t byte = data[n]; if (" ts
  let (.unary .logicalNot e,rest) ← expression {} ts | none
  return (.fixed 0,.while_ e,← consume ") break; }" rest)

private def publish (idx : Place) (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer dst),tail) ← expression {} (← consume "if (n) {" ts) | none
  let rest ← expected (word idx) (← consume "= data[n-1];" tail)
  return (dst,← consume "+= n; } } }" rest)

private def branch (ts : Tokens) : Option (Expr × String × String × Tokens) := do
  let (test,rest) ← expression {} (← consume "if (" ts)
  let (yes,rest) ← jump (← consume ")" rest)
  let (no,rest) ← jump rest
  return (test,yes,no,rest)

private def visible : Place → Bool
  | .name id | .deref (.name id) => !["end","data","count","n","hit","byte","memchr"].contains id
  | _ => false

private def eligible : Limit → Bool
  | .fixed _ => true
  | .arg p => visible p

def parse (ts : Tokens) : Option (Plan × Tokens) := do
  let (limit,view,pos,rest) ← bound ts
  let (key,query,rest) ← scan (← pointer view pos rest)
  let (last,rest) ← publish pos rest
  let (test,yes,no,tail) ← branch rest
  guard ([view,pos,last].all visible && eligible limit && eligible key)
  return (⟨view,pos,limit,key,query,last,test,yes,no,""⟩,tail)

end Vive.C.Views.Seeking
