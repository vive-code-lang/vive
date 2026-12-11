-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Form
import Vive.C.Scalar.WordExpressions
import Vive.Core.LowWord.Rules

/-! An ordinary label can compute only the low word if it stores
    to a 32-bit destination or applies a 32-bit mask. A point
    action in the affine body may use full-width arithmetic. -/
namespace Vive.C.Views.Affine
open Scalar (Place Expr)
open Scalar.WordExpressions (wordBinary small)
open Counted (operand constant)

structure Width where
  op : Core.IR.Bin
  place : Place
  i : Nat
  dst : Nat
  k : UInt64

def Width.input (x : Width) (vars : Vars) :=
  if word32 vars x.i then Expr.cast .u64 (operand x.place) else operand x.place

def Width.full (x : Width) (vars : Vars) := wordBinary x.op (x.input vars) (constant x.k)
def Width.low (x : Width) := wordBinary x.op (small (operand x.place)) (small (constant x.k))

def Width.read (vars : Vars) (p : Place) (cold : Expr) : Option Width := do
  let .binary bin (.cast .u32 (.load (.outer q))) (.cast .u32 (.literal .u64 k)) := cold | none
  let op ← match bin with
    | .mul => some Core.IR.Bin.mul
    | .add => some .add
    | .band => some .band
    | _ => none
  return ⟨op,q,← number? vars q,← number? vars p,k.toNat.toUInt64⟩

def matchingWidth (vars : Vars) (p : Place) (hot cold : Expr) : Prop :=
  match Width.read vars p cold with
  | none => False
  | some x =>
    hot = x.full vars ∧ cold = x.low ∧ number? vars x.place = some x.i ∧ number? vars p = some x.dst ∧
    Core.LowWord.modular x.op ∧ (word32 vars x.dst ∨ (x.op = .band ∧ x.k.toNat < 2^32))
instance : Decidable (matchingWidth vars p a b) := by unfold matchingWidth; split <;> infer_instance

end Vive.C.Views.Affine
