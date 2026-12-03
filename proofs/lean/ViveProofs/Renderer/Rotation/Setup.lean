-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Rotation.Assemble
import Vive.C.Scalar.Rotation.Body

/-! Values of the first five immutable locals before the feature
    guard. None of the initializers writes to the outer store. -/
namespace ViveProofs.Renderer.Rotation.Setup
open Vive.C.Scalar (Expr Store Address Number)
open Vive.C.Scalar.Rotation (state source amount start steps above add Locals Prelude prelude)
open Vive.Core.IR (WordWidth)
open Unsigned (ty U Fits)
variable {w : WordWidth} {addr : Address} {s : Store} {t : Expr} {n : Nat}

abbrev num (w : WordWidth) (n : Nat) : Number := ⟨ty w,n⟩

theorem push (val : U ((state s vars).lookup addr) t w n) (fit : Fits w n) :
    add s addr vars (ty w) t = some (vars ++ [num w n]) := by
  unfold U Unsigned.Val Eval at val
  simp [add,val,Vive.C.Scalar.converted,Unsigned.convert fit]

def distance (w : WordWidth) (left : Bool) (n : UInt64) := Counts.amount w left (n.toNat%64)
def incoming (n : UInt64) := n.toNat%64
def high (w : WordWidth) (x : UInt64) := x.toNat >>> w.bits
def initial (w : WordWidth) (left : Bool) (x n : UInt64) : Locals :=
  [num .u64 x.toNat,num .u64 n.toNat,num .u32 (incoming n),num .u32 (distance w left n),num .u64 (high w x)]

theorem narrow (n : Nat) (h : n < 64) : Fits .u32 n := by change n < 2^32; omega
theorem inc (n : UInt64) : incoming n < 64 := Nat.mod_lt _ (by decide)
theorem dist (w : WordWidth) (left : Bool) (n : UInt64) : distance w left n < 64 := Counts.amount_bound left (inc n)
theorem fit_high (w : WordWidth) (x : UInt64) : Fits .u64 (high w x) := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) x.toNat_lt

def Param (s : Store) (addr : Address) (x : Expr) (n : UInt64) :=
  ∀ vars, U ((state s vars).lookup addr) x .u64 n.toNat

theorem prepare (small : w ≠ .u64) (a_ : Param s addr a x) (b_ : Param s addr b y) :
    (prelude w left native_ a b).eval s addr = some (initial w left x y) := by
  let pair := [num .u64 x.toNat,num .u64 y.toNat]
  let triple := pair ++ [num .u32 (incoming y)]
  let four := triple ++ [num .u32 (distance w left y)]
  have r₁ : add s addr [] .u64 a = some [num .u64 x.toNat] := push (a_ _) x.toNat_lt
  have r₂ : add s addr [num .u64 x.toNat] .u64 b = some pair := push (b_ _) y.toNat_lt
  have cnt : U ((state s pair).lookup addr) amount .u64 y.toNat := rfl
  have r₃ : add s addr pair .u32 (Vive.C.Scalar.Rotation.incoming amount) = some triple :=
    push (Counts.initial cnt) (narrow _ (inc y))
  have amt : U ((state s triple).lookup addr) start .u32 (incoming y) := rfl
  have r₄ : add s addr triple .u32 (Vive.C.Scalar.Rotation.distance w left start) = some four :=
    push (Counts.complement small (inc y) amt left) (narrow _ (dist w left y))
  have val : U ((state s four).lookup addr) source .u64 x.toNat := rfl
  have r₅ : add s addr four .u64 (Vive.C.Scalar.Rotation.high w source) = some (initial w left x y) :=
    push (Counts.high_val small val) (fit_high w x)
  simp only [Prelude.eval,prelude,r₁,r₂,r₃,r₄,r₅,Option.bind_eq_bind,Option.some_bind]

end ViveProofs.Renderer.Rotation.Setup
