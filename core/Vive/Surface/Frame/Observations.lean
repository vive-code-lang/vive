-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

namespace Vive.Surface.Frame

/-- Typed operands of an expression before its individual word operations
    are placed. Only a correspondence query retains these spans. -/
structure Calculation where
  operator : String
  wrapping : Bool
  left : String
  right : String
  result : String
  start : Nat
  stop : Nat
  refusal : Option String
  deriving Inhabited

structure ScalarRead where
  place : String
  saved : String
  start : Nat
  stop : Nat := 0
  deriving Inhabited

/-- Control surrounding one test. A logical left operand can resume
    evaluation at the first command of the right operand. -/
inductive BooleanContext (α : Type) where
  | result (yes no : α)
  | negate (outer : BooleanContext α)
  | both (rhs : α) (outer : BooleanContext α)
  | either (rhs : α) (outer : BooleanContext α)
  deriving Inhabited

inductive Alternatives where
  | condition (context : BooleanContext String)
  | branch (yes no : Option String)
  | select (dst : String) (yes no : Nat)
  deriving Inhabited

structure Predicate where
  operator : String
  negate : Bool
  left : String
  right : String
  site : Nat
  alternatives : Alternatives
  deriving Inhabited

/-- Framed loops publish the visible value before the body starts. -/
inductive RangeItem (place : Type) where
  | index (dst : place)
  | byte (dst src : place)
  | word (dst src : place)
  deriving Repr

/-- The binder identifies the authored loop. Keep its initial index,
    captured upper bound and labels for the traversal proof reader. -/
structure CountLoop where
  binder : Token
  first : String
  limit : String
  index : String
  test : String
  body : String
  advance : String
  stop : String
  item : Option (RangeItem String)
  tables : Option (String × String)
  inclusive : Bool := false
  deriving Repr

/-- The emitter and lexical reader compute their own bounds and binding
    actions. Both describe the resulting control edges with these slots. -/
structure RangeSeed (α : Type) where
  first : String
  limit : String
  cursor : String
  item : Option (RangeItem String)
  deliver : α
  tables : Option (String × String)

def RangeSeed.describe (s : RangeSeed α) (binder : Token) (inclusive : Bool)
    (test body advance stop : String) : CountLoop :=
  ⟨binder,s.first,s.limit,s.cursor,test,body,advance,stop,s.item,s.tables,inclusive⟩

/-- Positions relative to an emitted sequence of commands. -/
structure OperandSpans where
  calculations : Array Calculation := #[]
  reads : Array ScalarRead := #[]
  predicates : Array Predicate := #[]

def OperandSpans.appendAt (p h : OperandSpans) (offset : Nat) : OperandSpans :=
  {calculations := p.calculations ++ h.calculations.map (fun c => {c with start := offset+c.start, stop := offset+c.stop}),
   reads := p.reads ++ h.reads.map (fun r => {r with start := offset+r.start, stop := offset+r.stop}),
   predicates := p.predicates ++ h.predicates.map (fun r => {r with site := offset+r.site})}

/-- Pending reads belong to their lexical evaluation group. Count loops
    identify their control flow by label and retain declaration order. -/
structure Observed extends OperandSpans where
  pending : Array ScalarRead := #[]
  counts : Array CountLoop := #[]

end Vive.Surface.Frame
