-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Syntax

/-! Each tiled operand contributes a base width and stride. The
    original C expression checks the available room before division.
    Record the conditions in the order encountered from the final
    conjunct back to the initial index test. -/
namespace Vive.C.Views.Tiling
open Scalar (Place Expr)
open Counted (operand constant)

structure Limit where
  view : Place
  size : UInt64
  stride : UInt64
  deriving DecidableEq, Repr

def columns := operand (.name "aff_columns")
def extent (p : Place) := operand (.field p "len")
def start (idx : Place) := Expr.andAlso (.binary .eq (operand idx) (constant 0)) (.binary .gt columns (constant 0))

def require (l : Limit) (prior : Expr) :=
  Expr.andAlso (.andAlso prior (.binary .ge (extent l.view) (constant l.size)))
    (.binary .le (.binary .sub columns (constant 1))
      (.binary .div (.binary .sub (extent l.view) (constant l.size)) (constant l.stride)))

def expected (idx : Place) (limits : List Limit) := limits.foldr require (start idx)

def limits? : Expr → List Limit
  | .andAlso (.andAlso prior (.binary .ge (.load (.outer (.field v "len"))) (.literal _ size)))
      (.binary .le _ (.binary .div _ (.literal _ stride))) =>
    ⟨v,size.toNat.toUInt64,stride.toNat.toUInt64⟩ :: limits? prior
  | _ => []

def bindColumns (lookup : Scalar.Lookup) (n : UInt64) : Scalar.Lookup := fun p =>
  if p == .outer (.name "aff_columns") then some ⟨.u64,some n.toNat,false⟩ else lookup p

end Vive.C.Views.Tiling
