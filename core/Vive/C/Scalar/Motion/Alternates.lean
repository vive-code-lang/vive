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

def alternate : Expr → Expr
  | .binary op x y =>
    if op = .band ∧ (smallMask x ∨ smallMask y) then .binary .band (.cast .u32 x) (.cast .u32 y)
    else if op = .add ∧ y = .literal .u64 0 then x else .binary op x y
  | .cond c x y => .wordSelect c x y
  | e => e

def Need.spelling (n : Need) (want : Option Expr) (m : Memo) :=
  let alt := n.substitute (alternate m.expr)
  if want = some alt then alt else n.substitute m.expr

def Need.projection (n : Need) (want : Option Expr) (m : Memo) :=
  match want with
  | some e => if (equivalent? m e).isSome then e else n.spelling want m
  | none => n.spelling want m

def wanted : Block → Option Expr
  | .transfer ⟨[],[.assign _ e],_⟩ => some e
  | _ => none

end Vive.C.Scalar.Motion
