-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.C.Views.Packed
import Vive.C.Statement

/-! The refusal expression is checked against the logical field. For
    a literal offset the comparison uses the precomputed end, and
    for a dynamic offset it subtracts the width only after checking
    that the length covers it. -/
namespace Vive.Core.Native.ViewC.Packed
open C.Scalar (Expr Place)

def short (view : Place) (index : Arg) (l : ByteLayout) : Expr :=
  let len := Expr.load (.outer (.field view "len"))
  match index with
  | .lit n => match l.literalEnd? n with
    | some stop => .binary .lt len (.literal .u64 stop.toNat)
    | none => .literal .int 1
  | .reg _ =>
    let width := Expr.literal .int l.bytes
    .orElse (.binary .lt len width) (.binary .gt (.load (.temp 0)) (.binary .sub len width))

def room (check : Bool) (view : Place) (index : Arg) (l : ByteLayout) : Option Expr :=
  if check then some (short view index l) else none

def large (check : Bool) (l : ByteLayout) : Option Expr :=
  if check && l.bytes != 8 then some (.binary .gt (.load (.temp 1)) (.literal .u64 l.maxValue.toNat))
  else none

def either : Option Expr → Option Expr → Option Expr
  | some x,some y => some (.orElse x y)
  | none,x | x,none => x

def branch (bad : Option Expr) (no : Nat) := bad.map (·,C.label no)

end Vive.Core.Native.ViewC.Packed
