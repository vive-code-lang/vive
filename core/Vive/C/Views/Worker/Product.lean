-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.WordProduct
import Vive.C.Views.Worker.Variables

/-! The paired multiplication in a mixed worker is a scoped
    immutable product followed by two assignments. Both fields
    are taken from the snapshot before either destination changes. -/
namespace Vive.C.Views
open Scalar (Expr Place Fragment)

structure Product where
  left : Expr
  right : Expr
  high : Place
  low : Place
  finish : String
  deriving DecidableEq, Repr

namespace Product
open Scalar.WordProduct (full)
def captured := Expr.load (.temp 0)
def top := Scalar.WordProduct.high captured
def bottom := Scalar.WordProduct.low captured

def read (f : Fragment) : Option Product := do
  let ⟨[.uwide],[.initializeConst 0 (.binary .mul (.cast .uwide (.cast .u64 x)) (.cast .u64 y)),
      .assign (.outer h) t,.assign (.outer l) b],finish⟩ := f | none
  guard (t == top && b == bottom)
  return ⟨x,y,h,l,finish⟩

def snapshot (n : Scalar.Number) : Scalar.Lookup := fun obj =>
  if obj == Scalar.Object.temp 0 then some ⟨.uwide,some n.val,false⟩ else none

def fields (p : Product) (get : Scalar.Lookup) : Option (UInt64 × UInt64) := do
  let amount ← (full p.left p.right).eval get
  let temp := snapshot amount
  return (← value temp top,← value temp bottom)

def prepare (p : Product) (vars : Vars) (s : Slots) : Option (Slots × UInt64) := do
  let (hi,lo) ← p.fields (lookup vars s)
  return (← putWord vars s p.high hi,lo)

end Product
end Vive.C.Views
