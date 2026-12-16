-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Exchange
import Vive.C.Scalar.Parser

/-! A C exchange acts either on two residents of a store or on a
resident and a separate object. Each transfer includes the type and
full subobject paths of one three-assignment exchange. -/
namespace Vive.C.Exchange
open Scalar (Place Expr)
open Compaction.Rearrange (Leaf Path)

inductive Root where
  | object (p : Place)
  | cell (cast : Option String) (store : Place) (index : Expr)
  deriving DecidableEq,Repr

structure Home where
  root : Root
  path : Path
  deriving DecidableEq,Repr

def Home.extend (h : Home) (suffix_ : Path) : Home := ⟨h.root,h.path++suffix_⟩

def Home.var : Place → Home
  | .field p name => (var p).extend [name]
  | p => ⟨.object p,[]⟩

def Home.cell (cast : Option String) (store : Place) (index : Expr) : Home := ⟨.cell cast store index,[]⟩

structure Assignment where
  type_ : String
  pointer : Bool
  left : Home
  right : Home
  deriving DecidableEq,Repr

def assignment (a b : Home) (slot : Leaf) : Assignment :=
  ⟨slot.type_,slot.pointer,a.extend slot.path,b.extend slot.path⟩

inductive Condition where
  | compare (value : Expr)
  | present (fn : String) (store : Place) (index : Expr)
  deriving DecidableEq,Repr

inductive Body where
  | single (actions : List Assignment)
  | reverse (lo width : Expr) (actions : List Assignment)
  deriving DecidableEq,Repr

structure Block where
  guard_ : Condition
  body : Body
  yes : String
  no : String
  /-- A whole product is copied through a temporary of this declared type. -/
  snapshot : Option String
  deriving DecidableEq,Repr

end Vive.C.Exchange
