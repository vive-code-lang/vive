-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage
import Vive.C.Resources.Path

/-! The storage shape of a native resource. Arrays retain their
count and element shape. Products retain their member order. -/
namespace Vive.C.Resources

mutual
inductive Shape where
  | word
  | atom (cType : String)
  | link (key : Nat) (name : String)
  | owner
  | product (members : Shapes)
  | fixed (items : Shapes)
  | nullable (key : Path) (full : Nat) (fields : Shapes)
  | tagged (cases : Shapes)
  | array (count : Nat) (elem : Shape)
  | arrayPrefix (capacity : Nat) (elem : Shape)
  | cell (elemType : String) (visited : Bool) (elem : Shape)
  | store (kind : Kind) (elemType : String) (visited : Bool) (elem : Shape)
  deriving Repr,DecidableEq,Inhabited

inductive Shapes where
  | nil
  | cons (head : Shape) (rest : Shapes)
  deriving Repr,DecidableEq,Inhabited
end

def Shapes.toList : Shapes → List Shape
  | .nil => []
  | .cons t ts => t :: ts.toList

def Shapes.ofList : List Shape → Shapes
  | [] => .nil
  | t :: ts => .cons t (ofList ts)

@[simp] theorem Shapes.roundtrip (xs : List Shape) : (Shapes.ofList xs).toList = xs := by
  induction xs <;> simp_all [ofList,toList]

def Shape.width : Shape → Nat
  | .product fields => fields.toList.length
  | _ => 0

def offset (before : List Shape) := (before.map Shape.width).sum

def discriminant (types : Shapes) :=
  if types.toList.length ≤ 256 then "uint8_t"
  else if types.toList.length ≤ 65536 then "uint16_t"
  else "size_t"

end Vive.C.Resources
