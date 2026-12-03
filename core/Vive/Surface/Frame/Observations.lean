-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  framed : Bool := true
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

structure Observed where
  /-- The lexical checker validates these homes and entry points against
      the actual selected instructions. A parameter uses its procedure's site. -/
  homes : Array (((Nat × Nat) × String) × String) := #[]
  starts : Array ((Nat × Nat) × Nat) := #[]
  calculations : Array Calculation := #[]
  reads : Array ScalarRead := #[]
  pending : Array ScalarRead := #[]
  predicates : Array Predicate := #[]

end Vive.Surface.Frame
