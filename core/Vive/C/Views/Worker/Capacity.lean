-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Tiling.Limits

/-! Additional per-operand capacity tests of an ordered loop. A
    view can have an initial byte offset and a stride. The optional
    offset is checked before subtraction in the unsigned expression. -/
namespace Vive.C.Views
open Scalar (Expr Place Tokens)
open Counted (operand constant)

structure Capacity where
  trip : Ordered
  guard_ : Expr
  deriving Repr, DecidableEq

namespace Capacity

def allowed (get : Scalar.Lookup) (e : Expr) (trip : Ordered) : Option Bool := do
  let count ← value get trip.count
  if trip.takes count then test get e else some false

def choose (c : Capacity) (get : Scalar.Lookup) :=
  (allowed get c.guard_ c.trip).map fun yes => if yes then c.trip.yes else c.trip.no

def parse (ts : Tokens) : Option (Capacity × Tokens) := do
  let (count,lo,hi,.symbol "&&" :: rest) ← Ordered.interval ts | none
  let (cond_,rest) ← Scalar.Parser.expression {} rest
  let (t,rest) ← Ordered.body count lo hi rest
  return (⟨t,cond_⟩,rest)

structure Test where
  view : Place
  offset : Option UInt64
  stride : UInt64
  deriving Repr, DecidableEq

def Test.start (c : Test) := (c.offset.getD 0).toNat

def Test.exprFor (c : Test) (bound : Expr) : Expr :=
  let room := Tiling.extent c.view
  let enough := fun k => Expr.binary .le bound (.binary .div k (constant c.stride))
  match c.offset with
  | none => enough room
  | some x => .andAlso (.binary .ge room (constant x)) (enough (.binary .sub room (constant x)))

def Test.expr (c : Test) (bound : Place) := c.exprFor (operand bound)

def Test.pattern? : Expr → Option (Expr × Test)
  | .binary .le limit (.binary .div (.load (.outer (.field v "len"))) (.literal _ step)) =>
    some (limit,⟨v,none,step.toNat.toUInt64⟩)
  | .andAlso (.binary .ge (.load (.outer (.field v "len"))) (.literal _ k))
      (.binary .le limit (.binary .div _ (.literal _ step))) =>
    some (limit,⟨v,some k.toNat.toUInt64,step.toNat.toUInt64⟩)
  | _ => none

def Test.from? (e : Expr) : Option (Place × Test) := do
  let (.load (.outer p),test_) ← Test.pattern? e | none
  return (p,test_)

inductive Tests where
  | single (c : Test)
  | both (l r : Tests)
  deriving Repr

def Tests.views : Tests → List Place
  | .single c => [c.view]
  | .both l r => l.views ++ r.views

def Tests.safe : Tests → Bool
  | .single c => c.stride != 0
  | .both l r => l.safe && r.safe

def Tests.expr (bound : Place) : Tests → Expr
  | .single c => c.expr bound
  | .both l r => .andAlso (l.expr bound) (r.expr bound)

def propose (e : Expr) : Option (Place × Tests) := do
  if let some (k,t) := Test.from? e then return (k,.single t)
  match e with
  | .andAlso l r =>
    let (p,a) ← propose l
    let (_,b) ← propose r
    return (p,.both a b)
  | _ => none

def claims (c : Capacity) (vars : Vars) : List (Nat × Nat) := Id.run do
  let some (bound,ts) := propose c.guard_ | return []
  let some i := word? vars bound | return []
  return ts.views.filterMap fun v => (view? vars v).map (·,i)
end Capacity
end Vive.C.Views
