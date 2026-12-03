-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Names

/-! The Boolean structure of the original expression. The right
    operand is demanded on true by conjunction and on false by
    disjunction. An interrupted operand interrupts the condition. -/
namespace Vive.Compiler.Correspondence.Framed.Condition
open Surface (Expr)

inductive Tree (α : Type) where
  | atom (value : α)
  | negate (arg : Tree α)
  | join (needs : Bool) (lhs rhs : Tree α)

def written : Expr → Tree Expr
  | .unary t e => if t.text = "!" then .negate (written e) else .atom (.unary t e)
  | .binary t a b =>
    if t.text = "&&" then .join true (written a) (written b)
    else if t.text = "||" then .join false (written a) (written b)
    else .atom (.binary t a b)
  | e => .atom e

def Tree.map (f : α → β) : Tree α → Tree β
  | .atom x => .atom (f x)
  | .negate x => .negate (x.map f)
  | .join n x y => .join n (x.map f) (y.map f)

/-- Answering a condition threads the state through exactly those
    operands demanded by the preceding answers. -/
inductive Answers (operand : α → σ → Option Bool → σ → Prop) : Tree α → σ → Option Bool → σ → Prop
  | atom (reply : operand x a status b) : Answers operand (.atom x) a status b
  | negate (arg : Answers operand x a status b) : Answers operand (.negate x) a (status.map Bool.not) b
  | next (lhs : Answers operand x a (some n) b) (rhs : Answers operand y b status c) :
      Answers operand (.join n x y) a status c
  | stop (lhs : Answers operand x a status b) (halt : status ≠ some n) : Answers operand (.join n x y) a status b

theorem Answers.join_iff : Answers f (.join n x y) a status b ↔
    (∃ mid, Answers f x a (some n) mid ∧ Answers f y mid status b) ∨
      (Answers f x a status b ∧ status ≠ some n) := by
  constructor
  · intro h
    cases h with
    | next l r => exact .inl ⟨_,l,r⟩
    | stop l h => exact .inr ⟨l,h⟩
  · rintro (⟨_,h,r⟩|⟨l,h⟩)
    · exact .next h r
    · exact .stop l h

structure Words where
  operator : String
  left : String
  right : String
  scope : PlaceScope

structure Atom (α : Type) where
  first : α
  last : α
  test? : Option (α × Bool)
  words? : Option Words

structure Site where
  term : Expr
  atoms : List (Atom String)
  yes : String
  no : String

def Tree.decorate (t : Tree α) (xs : List β) :
    Option ({u : Tree (α × β) // u.map Prod.fst = t} × List β) := do
  match t with
  | .atom a =>
    let x::rest := xs | none
    return (⟨.atom (a,x),rfl⟩,rest)
  | .negate e =>
    let (q,rest) ← e.decorate xs
    return (⟨.negate q.val,congrArg Tree.negate q.property⟩,rest)
  | .join n x y =>
    let (lhs,rest) ← x.decorate xs
    let (rhs,rest) ← y.decorate rest
    return (⟨.join n lhs.val rhs.val,by simp [Tree.map,lhs.property,rhs.property]⟩,rest)

end Vive.Compiler.Correspondence.Framed.Condition
