-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.C.Scalar.TokenReader
import Vive.C.Views.Lanes.Window

/-! A first-match prelude clamps the search to the visible
    descriptor. Read its loop, memchr or repeated-byte exit and
    the scalar condition that follows. -/
namespace Vive.C.Views.Seeking
open Scalar (Place Expr)
open Lanes (Limit word)

open Scalar.Header (consume)
open Scalar.Parser (expression jump)

inductive Query where
  | needle
  | repeated (miss : String)
  | while_ (predicate : Expr)
  deriving Repr, DecidableEq

def Query.exit? : Query → Option String
  | .repeated l => some l
  | _ => none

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

private abbrev Read := Scalar.TokenReader

private def skip (s : String) : Read Unit := fun ts => (consume s ts).map ((),·)
private def arg (s : String) : Read Expr := fun ts => (consume s ts).bind (expression {})
private def expect (s : String) (e : Expr) : Read Unit := do guard ((← arg s) == e)
private def target (s : String) : Read String := fun ts => (consume s ts).bind jump

private def clipped : Read Place := do
  let .load (.outer (.field view "len")) ← arg "if (end >" | failure
  expect ") end =" (word (.field view "len"))
  skip ";"
  return view

private def pointer (view idx : Place) : Read Unit := do
  expect "const uint8_t *data =" (.binary .add (word (.field view "data")) (word idx))
  expect "; const size_t count = (size_t)(end -" (word idx)
  skip ");"

private def library : Read (Limit × Query) := do
  let .binary cmp e bound ← arg "count; if (" | failure
  guard (cmp == .le && bound == .literal .int 255)
  let some key := Limit.read e | failure
  expect ") { if (*data == (uint8_t)" e
  expect ") n=0; else { const uint8_t *hit = (const uint8_t *)(memchr)(data+1,(int)" e
  skip ",count-1); if (hit) n = (size_t)((uintptr_t)hit - (uintptr_t)data); } }"
  return (key,.needle)

private def scan : Read (Limit × Query) := do
  let .unary .logicalNot e ← arg "0; for (; n < count; ++n) { const uint64_t byte = data[n]; if (" | failure
  skip ") break; }"
  return (.fixed 0,.while_ e)

private def visible : Place → Bool
  | .name id | .deref (.name id) => !["end","data","count","n","hit","byte","memchr","vv_byte_mismatch"].contains id
  | _ => false

private def eligible : Limit → Bool
  | .fixed _ => true
  | .arg p => visible p

private def taken : Read (Expr × String) := do return (← arg "if (",← target ")")

private def branch : Read (Expr × String × String) := do
  let (test,yes) ← taken
  return (test,yes,← jump)

private def cursor (op : Scalar.Binary) : Read Place := do
  let .binary cmp (.load (.outer pos)) rhs ← arg "if (" | failure
  guard (cmp == op && rhs == word (.name "end"))
  return pos

private def publish (pos : Place) : Read Place := do
  let .load (.outer last) ← arg "if (n) {" | failure
  expect "= data[n-1];" (word pos)
  skip "+= n; } } }"
  return last

private def ordinary (limit : Limit) : Read Plan := do
  let view ← clipped
  let pos ← cursor .lt
  skip ") {"
  pointer view pos
  skip "size_t n ="
  let (key,query) ← library <|> scan
  let last ← publish pos
  let (test,yes,no) ← branch
  return ⟨view,pos,limit,key,query,last,test,yes,no,""⟩

private def mismatch (pos : Place) : Read (Limit × String × Place) := do
  let some key := Limit.read (← arg "uint64_t n; if (vv_byte_mismatch(data,count,") | failure
  expect ",&n)) {" (word pos)
  let .load (.outer last) ← arg "+= n;" | failure
  let miss ← target "= data[n];"
  expect "}" (word last)
  skip "= data[count-1];"
  return (key,miss,last)

private def assign (pre : String) (dst : Place) (rhs : Expr) : Read Unit := do
  expect pre (word dst)
  expect "=" rhs

/-- Both paths after a fitted run must resume the same scalar test. -/
private def exhausted (p : Plan) : Read Plan := do
  let len := word (.field p.view "len")
  expect "if (" (.binary .le p.limit.expr len)
  assign ") {" p.cursor p.limit.expr
  guard ((← target ";") == p.no)
  assign "}" p.cursor len
  skip "; }"
  guard ((← branch) == (p.test,p.yes,p.no))
  return p

private def repeated (limit : Limit) : Read Plan := do
  let pos ← cursor .ge
  let done_ ← target ")"
  let (outside,body) ← taken
  let view ← clipped
  guard (outside == .binary .ge (word pos) (word (.field view "len")))
  pointer view pos
  let (key,miss,last) ← mismatch pos
  exhausted ⟨view,pos,limit,key,.repeated miss,last,.binary .lt (word pos) limit.expr,body,done_,""⟩

def parse : Scalar.TokenReader Plan := do
  let some limit := Limit.read (← arg "{ uint64_t end =") | failure
  skip ";"
  let p ← ordinary limit <|> repeated limit
  guard ([p.view,p.cursor,p.last].all visible && eligible limit && eligible p.key)
  return p

end Vive.C.Views.Seeking
