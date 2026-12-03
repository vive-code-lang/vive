-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Aliases
import Vive.C.Scalar.Motion.Affine

/-! Alternative spellings of the same value in the ordinary loop.
    A small literal mask allows 32-bit evaluation. A conditional
    may appear as a word-selection helper at its original site. -/
namespace Vive.C.Scalar.Motion

def smallMask : Expr → Bool
  | .literal _ n => decide (n < 2^32)
  | _ => false

def extreme? : Option Expr → Option Bool
  | some (.wordExtreme greater ..) => some greater
  | _ => none

def selection (want : Option Expr) (test x y : Expr) :=
  match extreme? want with
  | none => Expr.wordSelect test x y
  | some greater =>
    let l := if greater then y else x
    let r := if greater then x else y
    if test = Expr.binary .lt l r ∨ test = Expr.binary .le l r then Expr.wordExtreme greater l r
    else .wordSelect test x y

def alternate (want : Option Expr) : Expr → Expr
  | .binary op x y =>
    if op = .band ∧ (smallMask x ∨ smallMask y) then .binary .band (.cast .u32 x) (.cast .u32 y)
    else if op = .add ∧ y = .literal .u64 0 then x else .binary op x y
  | .cond c x y => selection want c x y
  | e => e

def Need.spelling (n : Need) (want : Option Expr) (m : Memo) :=
  let alt := n.substitute (alternate want m.expr)
  if want = some alt then alt else n.substitute m.expr

def Need.projection (n : Need) (want : Option Expr) (m : Memo) :=
  match want with
  | some e => if n.substitute e = m.expr then e else if (equivalent? n m e).isSome then e else n.spelling want m
  | none => n.spelling want m

def wanted : Block → Option Expr
  | .transfer ⟨[],[.assign _ e],_⟩ => some e
  | _ => none

end Vive.C.Scalar.Motion
