-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Parser
import Vive.Core.IR.Object

namespace Vive.C.Objects
open Scalar (Expr Place)

/-- The value-side lvalue of an inline object copy. A subscript
    denotes the corresponding element of the wrapper's data array. -/
inductive Path where
  | variable (id : String)
  | point (base : Path)
  | member (base : Path) (name : String)
  | index (base : Path) (id : String)
  deriving Repr, DecidableEq

def Path.ofPlace : Place → Path
  | .name id => .variable id
  | .deref b => .point (ofPlace b)
  | .field b name => .member (ofPlace b) name

structure Element where
  view : Place
  index : Expr
  deriving Repr, DecidableEq

inductive Delta where
  | offset (bytes : Nat)
  | stride (id : String) (bytes : Nat)
  deriving Repr, DecidableEq

/-- The byte-side address in a memcpy or a published descriptor.
    The initial product uses sizeof the named C type or local. -/
structure Location extends Element where
  unit : String
  displacements : List Delta
  deriving Repr, DecidableEq

structure Move where
  load : Bool
  location : Location
  member : Path
  sizeOf_ : Path
  deriving Repr

inductive Comparison where
  | flag
  | minimum (bound : Int)
  | maximum (bound : Int)
  deriving Repr, DecidableEq

structure Predicate where
  path : Path
  comparison : Comparison
  deriving Repr

structure Inspection where
  type_ : String
  move : Move
  checks : List Predicate
  deriving Repr

inductive Repeat (α : Type) where
  | once (step : α)
  | loop (id : String) (count : Nat) (body : List (Repeat α))
  deriving Repr

abbrev Series (α : Type) := List (Repeat α)

structure Validation (α : Type) where
  checks : Series α
  failure : String
  deriving Repr

structure Guard extends Element where
  failure : String
  deriving Repr, DecidableEq

structure Publication where
  dst : Place
  type_ : String
  deriving Repr, DecidableEq

inductive StorageRange where
  | fixed (count : Nat)
  | initialized
  | unread (element : String)
  deriving Repr, DecidableEq

/-- A complete object statement after jump resolution. The syntax
    records both operands of each memcpy, each sizeof expression,
    all comparison constants and the scope of every loop. -/
inductive Fragment where
  | reborrow (dst src : Place) (shared : Bool) (yes : String)
  | whole (dst src : Place) (range : StorageRange) (yes : String)
  | fill (dst src : Place) (count : Nat) (yes : String)
  | window (dst : Publication) (src : Place) (off count : Expr) (unit : String) (mode : Core.ObjectShape.OpenMode) (yes no : String)
  | project (dst : Publication) (test : Guard) (validation : Option (Validation Inspection))
      (address : Location) (count : Nat) (yes : String)
  | read (dst : Place) (test : Guard) (localType : String) (copies : Series Move)
      (validation : Option (Validation Predicate)) (yes : String)
  | write (test : Guard) (temporary : Option (String × Place)) (copies : Series Move) (yes : String)
  | readLocal (dst : Place) (test : Guard) (type_ : String) (copies : Series Move) (yes : String)
  deriving Repr

end Vive.C.Objects
