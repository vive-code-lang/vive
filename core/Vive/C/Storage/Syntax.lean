-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Operators
import Vive.C.Storage.Layout

/-! C expressions that can designate stored objects, members and
array elements. A simple block may branch out between updates. -/
namespace Vive.C.Storage
open Scalar (CType Unary Binary)

mutual
  inductive Term where
    | literal (num : Scalar.Number)
    | name (id : String)
    | null
    | field (src : Term) (name : String)
    | index (base subscript : Term)
    | deref (pointer : Term)
    | address (obj : Term)
    | unary (op : Unary) (src : Term)
    | binary (op : Binary) (lhs rhs : Term)
    | logical (and_ : Bool) (lhs rhs : Term)
    | conditional (test yes no : Term)
    | assign (dst value : Term)
    | then_ (first last : Term)
    | cast (ty : Ty) (src : Term)
    | size (ty : Ty)
    | measure (value : Term)
    | offset (ty : Ty) (path : List String)
    | bump (value : Term) (increment after : Bool)
    | invoke (name : String) (args : Arguments)
    | initializer (name : String) (names : List (Option String)) (parts : Arguments)
    deriving DecidableEq, Repr

  inductive Arguments where
    | nil
    | cons (arg : Term) (rest : Arguments)
    deriving DecidableEq, Repr
end

inductive Action where
  | discard (expr : Term)
  | assign (dst src : Term)
  | modify (op : Binary) (dst src : Term)
  | branch (test : Term) (next : String)
  deriving DecidableEq, Repr

inductive Destination where
  | label (target : String)
  | result (code : Int)
  deriving DecidableEq, Repr

structure Block where
  actions : List Action
  next : Destination
  deriving DecidableEq, Repr

mutual
  def Term.calls (p : String → Bool) : Term → Bool
    | .invoke name args => p name || args.calls p
    | .conditional test yes no => test.calls p || yes.calls p || no.calls p
    | .measure _ => false
    | .initializer _ _ args => args.calls p
    | .assign x y | .then_ x y | .logical _ x y | .binary _ x y | .index x y => x.calls p || y.calls p
    | .unary _ x | .deref x | .address x | .field x _ | .cast _ x | .bump x .. => x.calls p
    | .literal _ | .name _ | .null | .size _ | .offset .. => false

  def Arguments.calls (p : String → Bool) : Arguments → Bool
    | .nil => false
    | .cons x xs => x.calls p || xs.calls p
end

def Block.calls (p : String → Bool) (b : Block) := b.actions.any fun
  | .assign x y | .modify _ x y => x.calls p || y.calls p
  | .discard x | .branch x _ => x.calls p

end Vive.C.Storage
