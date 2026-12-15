-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.C.Views.Lanes.Window
import Vive.C.Views.Seeking.Masked

/-! A first-match prelude clamps the search to the visible
    descriptor. Read its loop, memchr or repeated-byte exit and
    the scalar condition that follows. -/
namespace Vive.C.Views.Seeking
open Scalar (Place Expr)
open Lanes (Limit word)

open Scalar.Parser (jump)
open Read (skip arg expect target)

inductive Query where
  | needle
  | repeated
  | while_ (decisions : List (Expr × Bool))
  | masked (bits value : BitVec 8)
  deriving Repr, DecidableEq

inductive Fallback where
  | branch (test : Expr) (yes no : String)
  | jump (target : String)
  deriving Repr, DecidableEq

structure Plan where
  view : Place
  cursor : Place
  limit : Limit
  key : Limit
  query : Query
  last : Place
  fallback : Fallback
  head : String
  exit? : Option String
  deriving Repr, DecidableEq

def Plan.direct (p : Plan) := match p.fallback with
  | .branch .. => p.head ++ "_@fallback"
  | .jump label => label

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
  let some key := Limit.read (← arg "const uint64_t needle =") | failure
  skip "; const uint8_t *hit = NULL; if (needle <= 255) { if (*data == (uint8_t)needle) hit=data;"
  skip "else if (count > 1 && data[1] == (uint8_t)needle) hit=data+1;"
  skip "else if (count > 2) hit=(const uint8_t *)(memchr)(data,(int)needle,count); }"
  return (key,.needle)

private def scan : Read (Limit × Query) := do
  skip "size_t n = 0; for (; n < count; ++n) { const uint64_t byte = data[n];"
  let decisions ← Read.many do
    let test ← arg "if ("
    let pass ← (skip ") continue;" *> pure true) <|> (skip ") break;" *> pure false)
    return (test,pass)
  skip "}"
  return (.fixed 0,.while_ decisions)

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

private def ordinary (limit : Limit) (view pos : Place) : Read Plan := do
  pointer view pos
  let (key,query) ← library <|> scan
  if query == .needle then skip "size_t n = hit ? (size_t)((uintptr_t)hit - (uintptr_t)data) : count;"
  let last ← publish pos
  let (test,yes,no) ← branch
  return ⟨view,pos,limit,key,query,last,.branch test yes no,"",none⟩

private def slot (pre : String) (p : Place) := Read.equal (Read.after pre Read.load) p

private def byteAt (view pos : Place) (pre suffix : String) : Read Unit := do
  slot pre (.field view "data")
  slot "[" pos
  skip suffix

private def criterion (op : String) : Read (BitVec 8 × BitVec 8) := do
  let bits ← Read.after "&" Read.wordConstant
  let value ← Read.after (") " ++ op) Read.wordConstant
  guard (bits < 256 && value < 256)
  skip ")"
  return (.ofNat 8 bits,.ofNat 8 value)

private def sample (view pos last : Place) : Read ((BitVec 8 × BitVec 8) × String) := do
  byteAt view pos "=" "];"
  slot "if ((" last
  return (← criterion "!=", ← jump)

private def group (view pos : Place) (mask : BitVec 64 × BitVec 64) (words : Nat) : Read Unit := do
  slot "while (end -" pos
  Read.equal (Read.after ">=" Read.number) (words*8)
  skip ") {"
  for i in [:words] do
    slot s!"uint64_t q{i}; (memcpy)(&q{i}," (.field view "data")
    slot "+" pos
    Read.equal (Read.after "+" Read.number) (8*i)
    skip s!",sizeof q{i});"
  skip "if ("
  for i in [:words] do
    if i != 0 then skip "|"
    Read.equal (Read.after s!"((q{i} &" Read.wordConstant) mask.1.toNat
    Read.equal (Read.after ") ^" Read.wordConstant) mask.2.toNat
    skip ")"
  slot ") break;" pos
  Read.equal (Read.after "+=" Read.number) (words*8)
  skip "; }"

private def resume (view pos : Place) (miss : String) : Read Unit := do
  byteAt view pos "=" "];"
  Read.equal jump miss
  skip "}"

private def peek (view pos last : Place) (mask : BitVec 8 × BitVec 8) (miss : String) : Read Unit := do
  slot "if (end -" pos
  byteAt view pos ">= 8) { if ((" "+1]"
  Read.equal (criterion "!=") mask
  slot "{ ++" pos
  slot ";" last
  resume view pos miss

private def finish (view pos last : Place) (mask : BitVec 8 × BitVec 8) (miss : String) : Read Unit := do
  slot "} while (" pos
  byteAt view pos "< end && (" "]"
  Read.equal (criterion "==") mask
  slot "++" pos
  slot "; if (" pos
  slot "< end) {" last
  resume view pos miss
  Read.equal Read.load last
  byteAt view pos "=" "-1]; } }"

private def masked (limit : Limit) (view pos : Place) : Read Plan := do
  let last ← Read.load
  let (mask,miss) ← sample view pos last
  peek view pos last mask miss
  let wide := (Masked.fill mask.1 8, Masked.fill mask.2 8)
  group view pos wide 8
  group view pos wide 1
  finish view pos last mask miss
  return ⟨view,pos,limit,.fixed 0,.masked mask.1 mask.2,last,.jump (← jump),"",some miss⟩

private def fitted (limit : Limit) : Read Plan := do
  let view ← clipped
  let pos ← cursor .lt
  skip ") {"
  ordinary limit view pos <|> masked limit view pos

private def repeated : Read (Limit × Query) := do
  let some key := Limit.read (← arg "uint64_t n; if (vv_byte_mismatch(data,count,") | failure
  skip ",&n))"
  return (key,.repeated)

private def found (view pos : Place) : Read (Limit × Query × String × Place) := do
  let (key,query) ← repeated <|> library
  let (advance,read) ← if query == .needle then do
    expect "if (hit) {" (word pos)
    expect "= (size_t)((uintptr_t)hit - (uintptr_t)" (word (.field view "data"))
    pure (");","= *hit;")
  else do
    expect "{" (word pos)
    pure ("+= n;","= data[n];")
  let .load (.outer last) ← arg advance | failure
  let stop ← target read
  expect "}" (word last)
  skip "= data[count-1];"
  return (key,query,stop,last)

@[inline] private def assign (pre : String) (dst : Place) (rhs : Expr) : Read Unit := do
  expect pre (word dst)
  expect "=" rhs

/-- Both paths after a fitted run must resume the same scalar test. -/
private def exhausted (p : Plan) : Read Plan := do
  let .branch cond yes no := p.fallback | failure
  let len := word (.field p.view "len")
  expect "if (" (.binary .le p.limit.expr len)
  assign ") {" p.cursor p.limit.expr
  guard ((← target ";") == no)
  assign "}" p.cursor len
  skip "; }"
  guard ((← branch) == (cond,yes,no))
  return p

private def direct (limit : Limit) : Read Plan := do
  let pos ← cursor .ge
  let done_ ← target ")"
  let (outside,body) ← taken
  let view ← clipped
  guard (outside == .binary .ge (word pos) (word (.field view "len")))
  pointer view pos
  let (key,query,stop,last) ← found view pos
  let resume := Fallback.branch (.binary .lt (word pos) limit.expr) body done_
  exhausted ⟨view,pos,limit,key,query,last,resume,"",some stop⟩

def parse : Read Plan := do
  let some limit := Limit.read (← arg "{ uint64_t end =") | failure
  skip ";"
  let p ← fitted limit <|> direct limit
  let locals := ["end","data","count","n","hit","needle","byte","memchr","vv_byte_mismatch","memcpy"]
  let visible := Read.visible (locals ++ (List.range 8).map fun i => s!"q{i}")
  guard ([p.view,p.cursor,p.last].all visible && [limit,p.key].all (Limit.allowed visible))
  return p

end Vive.C.Views.Seeking
