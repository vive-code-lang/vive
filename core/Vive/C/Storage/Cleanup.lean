-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Layout
import Vive.C.Views.Search.Syntax

/-! The set of locations visited by a generated cleanup operation.
Both its argument type and child symbol come from the C declaration. -/
namespace Vive.C.Storage

inductive Visit where
  | field (path : List String)
  | array (length : Nat)
  | dense (elem : Ty)
  | sparse (elem : Ty)
  | unread (elem : Ty)
  | kept (elem : Ty)
  deriving DecidableEq, Repr

structure Cleanup where
  fn : String
  visit : Visit
  deriving DecidableEq, Repr

structure Destructor where
  name : String
  ty : Ty
  body : List Cleanup
  deriving DecidableEq, Repr

structure Catalog where
  observed : Bool := true
  types : Types := []
  cleanup : List Destructor := []
  searches : List Views.Search.Kernel := []
  deriving DecidableEq, Repr

end Vive.C.Storage
