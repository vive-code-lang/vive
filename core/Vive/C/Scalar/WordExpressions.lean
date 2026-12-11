-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.SignedShift
import Vive.C.Scalar.WordProduct

/-! Scalar C expressions for Core word operations. The loop readers
    and native instruction checks use the same shift and cast rules. -/
namespace Vive.C.Scalar.WordExpressions
open Core.IR (Bin Cmp)

def masked (x : Expr) := Expr.binary .band x (.literal .int 63)

def wordBinary (f : Bin) (x y : Expr) : Expr :=
  match f with
  | .add => .binary .add x y
  | .sub => .binary .sub x y
  | .mul => .binary .mul x y
  | .mulHi => WordProduct.high (WordProduct.full x y)
  | .band => .binary .band x y
  | .bor => .binary .bor x y
  | .xor => .binary .xor x y
  | .shl => .binary .shl x (masked y)
  | .shr => .binary .shr x (masked y)
  | .order => .binary .add
      (.cond (.binary .lt x y) (.literal .u64 0) (.literal .u64 1))
      (.cond (.binary .gt x y) (.literal .u64 1) (.literal .u64 0))
  | .ashr w => SignedShift.word w x y
  | .lanes op w => .wordLanes op w x y

def compare (f : Cmp) (x y : Expr) : Expr :=
  .binary (match f with | .eq => .eq | .lt => .lt | .le => .le) x y

def small (e : Expr) := Expr.cast .u32 e

def shift32 (x : Expr) (n : UInt64) : Expr :=
  let k := n.toNat % 64
  if k < 32 then .binary .shr (small x) (.literal .int k) else .literal .u64 0

end Vive.C.Scalar.WordExpressions
