-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.C.Scalar.Syntax

/-! C expressions in the constant-count rotation specialization.
    Parameters are expression trees, including reads from local objects. -/
namespace Vive.C.Scalar.Rotation
open Core.IR (WordWidth)

abbrev ty (w : WordWidth) := CType.fixed ⟨false,w⟩
def unsigned (n : Nat) := Expr.literal .u32 n
def int (n : Nat) := Expr.literal .int n

def incoming (n : Expr) := Expr.binary .band (.cast .u32 n) (int 63)
def distance (w : WordWidth) (left : Bool) (n : Expr) :=
  if left then Expr.binary .band (.binary .sub (unsigned w.bits) n) (int 63) else n
def high (w : WordWidth) (x : Expr) := Expr.binary .shr x (int w.bits)
def mask (w : WordWidth) := unsigned (2^w.bits-1)
def count (w : WordWidth) (n : Expr) := Expr.binary .band n (int (w.bits-1))
def opposite (w : WordWidth) (k : Expr) := count w (.binary .sub (unsigned 0) k)

def shifted (left : Bool) := Expr.binary (if left then .shl else .shr)
def lane (w : WordWidth) (left : Bool) (x k : Expr) :=
  let value := Expr.cast .u32 x
  Expr.binary .bor (shifted left value k) (shifted (!left) value (opposite w k))

def combine (w : WordWidth) (rotated high_ shift : Expr) :=
  let bits := Expr.cast .u32 (.binary .shl high_ (.binary .sub (int w.bits) shift))
  Expr.binary .band (.binary .bor rotated bits) (mask w)
def tail (w : WordWidth) (value shift : Expr) := Expr.binary .band (.binary .shr value shift) (mask w)
def fits (w : WordWidth) (shift : Expr) := Expr.binary .le shift (int w.bits)

def enabled (w : WordWidth) (builtin : Bool) (shift high_ : Expr) :=
  let outside := Expr.binary .gt shift (int w.bits)
  let genuine := Expr.orElse (.orElse (int (if builtin then 1 else 0)) (.binary .eq high_ (int 0))) (.compileTime shift)
  Expr.andAlso (.compileTime outside) (.orElse outside (.andAlso (.compileTime high_) genuine))

def intrinsic (w : WordWidth) (left : Bool) (value count_ : Number) :=
  let lane_ := BitVec.ofNat w.bits ((ty w).pattern value.val)
  let k := (ty w).pattern count_.val
  Number.mk (ty w) (if left then (lane_.rotateLeft k).toNat else (lane_.rotateRight k).toNat)

end Vive.C.Scalar.Rotation
