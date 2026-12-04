-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage

/-! The storage shape of a native resource. Arrays retain their
count and element shape. Products retain their member order. -/
namespace Vive.C.Resources

mutual
inductive Shape where
  | word
  | owner
  | product (members : Shapes)
  | array (count : Nat) (elem : Shape)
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

end Vive.C.Resources
