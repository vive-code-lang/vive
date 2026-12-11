-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Emission.Body

/-! The selected fused product in the instruction emitter. Each
    physical place is read under the scope of the product temporary. -/
namespace ViveProofs.Renderer.Product.Emission
open Vive.Core Native
open Vive.C.Scalar
open Vive.C (go)
open Renderer.Statement (plain)
open ScalarC (homes)
open ScalarC.Product (captured)
open IntegerSource (Code Captured)
variable {e : Emitter} {x y : Arg} {pair : WordProducts.Pair} {stmt : Vive.C.Statement}

def statement (e : Emitter) (pair : WordProducts.Pair) (x y : Arg) : Vive.C.Statement :=
  intro_ ++ e.arg x ++ ", " ++ e.arg y ++ "); " ++
    e.place pair.high ++ " = product.hi; " ++ e.place pair.low ++ " = product.lo; " ++ go pair.finish ++ " }"

theorem emits (normal : e.debugInfo.any (·.stepping) = false)
    (picked : WordProducts.followedBy? e.proc f dst x y yes = some pair) :
    Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window =
      .ok (statement e pair x y) := by
  unfold Instructions.emitOp Emitter.wordBinary
  simp only [normal,Bool.false_eq_true,↓reduceIte,picked]
  rfl

structure Locations where
  left : Expr
  right : Expr
  high : Place
  low : Place

def Locations.fragment (loc : Locations) (next : Nat) : Fragment :=
  block loc.left loc.right [.assign (.outer loc.high) (WordProduct.high captured),
    .assign (.outer loc.low) (WordProduct.low captured)] next

structure Issued (e : Emitter) (pair : WordProducts.Pair) (x y : Arg) (stmt : Vive.C.Statement) (loc : Locations) : Prop where
  left : (homes e).arg x = some loc.left
  right : (homes e).arg y = some loc.right
  high : (homes e).place pair.high = some loc.high
  low : (homes e).place pair.low = some loc.low
  captures : ∀ uses, Captured (plain uses stmt) (loc.fragment pair.finish)

private def outputs (hi lo : String) :=
  (hi ++ " = " ++ "product.hi" ++ "; ") ++ (lo ++ " = " ++ "product.lo" ++ "; ")

private theorem spelling (uses : Vive.C.Statement.Targets) :
    plain uses (statement e pair x y) = intro_ ++ e.arg x ++ ", " ++ e.arg y ++ "); " ++
      outputs (e.place pair.high) (e.place pair.low) ++ IntegerSource.jump pair.finish ++ " }" := by
  simp only [statement,Statement.append,Statement.text,Statement.append_text,Statement.text_append,Statement.jump,
    outputs,go,IntegerSource.jump,String.append_assoc]
  rfl

private theorem projections (hi_ : Operands.Simple sh (.load h) localScope)
    (lo_ : Operands.Simple sl (.load l) localScope) :
    Code localScope (outputs sh sl) [.assign h (WordProduct.high captured),.assign l (WordProduct.low captured)] :=
  (Code.assign hi_ (upper.power 1) (by decide)).concat (Code.assign lo_ (lower.power 1) (by decide))

theorem issued (normal : e.debugInfo.any (·.stepping) = false)
    (picked : WordProducts.followedBy? e.proc f dst x y yes = some pair) :
    ∃ stmt loc, Instructions.emitOp e plans pc (.bin f dst x y) yes no body gate fp window = .ok stmt ∧
      Issued e pair x y stmt loc := by
  obtain ⟨x_,lx,left⟩ := Operands.local_arg e x available
  obtain ⟨y_,ry,right⟩ := Operands.local_arg e y available
  obtain ⟨hi,lh,high_⟩ := Operands.local_place e pair.high available
  obtain ⟨lo,ll,low_⟩ := Operands.local_place e pair.low available
  refine ⟨_,⟨x_,y_,hi,lo⟩,emits normal picked,lx,ry,lh,ll,?_⟩
  intro uses
  rw [spelling]
  exact capture left right (projections high_ low_) pair.finish

end ViveProofs.Renderer.Product.Emission
