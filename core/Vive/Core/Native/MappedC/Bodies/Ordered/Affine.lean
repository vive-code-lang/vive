-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! Track affine word values relative to the counter at the start of
one admitted lap. Assignments can replace a computed value with
another cell having the same polynomial in the ring of uint64_t. -/
namespace Vive.Core.Native.MappedC.Bodies.Ordered
open Vive.C.Mapped.Body (Vars Updates)

structure Affine where
  slope : UInt64
  offset : UInt64
  deriving Repr, DecidableEq

def Affine.coordinate : Affine := ⟨1,0⟩
def Affine.literal (n : UInt64) : Affine := ⟨0,n⟩
def Affine.add (a : Affine) (n : UInt64) : Affine := ⟨a.slope,a.offset+n⟩
def Affine.mul (a : Affine) (n : UInt64) : Affine := ⟨a.slope*n,a.offset*n⟩
def Affine.next (a : Affine) (delta : UInt64) := a.add (delta*a.slope)

abbrev Forms := List (Nat × Affine)

def Forms.forget (forms : Forms) (dst : Nat) := forms.filter (·.1 != dst)
def Forms.record (forms : Forms) (dst : Nat) (a : Affine) := (dst,a) :: forms.forget dst

def Forms.arg (forms : Forms) : Arg → Option Affine
  | .reg i => forms.lookup i
  | .lit n => some (.literal n)

def literal? : Vive.C.Scalar.Expr → Option UInt64
  | .literal .u64 n => if 0 ≤ n ∧ n < 2^64 then some n.toNat.toUInt64 else none
  | _ => none

def polynomial (vs : Vars) (forms : Forms) : Vive.C.Scalar.Expr → Option Affine
  | .load (.outer p) => do
    let i ← vs.id? p
    guard (vs.type? i == some .word)
    forms.lookup i
  | .binary .mul x y => do return (← polynomial vs forms x).mul (← literal? y)
  | .binary .add x y => do return (← polynomial vs forms x).add (← literal? y)
  | .binary .sub x y => do return (← polynomial vs forms x).add (0 - (← literal? y))
  | term => (literal? term).map Affine.literal

def term (vs : Vars) (forms : Forms) : Vive.C.Mapped.Body.Expr → Option Affine
  | .value a => forms.arg a
  | .numeric e => polynomial vs forms e
  | _ => none

def written (vs : Vars) : Forms → Updates → Option Forms
  | fs,[] => some fs
  | fs,(d,e)::xs => do written vs (fs.record d (← polynomial vs fs e)) xs

end Vive.Core.Native.MappedC.Bodies.Ordered
