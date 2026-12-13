-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Checked

/-! Expected scalar C syntax of the unconditional typed integer
    instructions, including their conversions before promotion. -/
namespace Vive.Core.Native.ScalarC.Plain
open Vive.C.Scalar

/-- Bit casts may select a different destination width, and
    comparisons use boolean storage. -/
abbrev Compatible (op : IntOp) := op.fn == .bits ∨ op.fn.compares ∨ op.src = op.dst.rep

def resultType (op : IntOp) : CType :=
  if op.fn.compares then .boolean else .fixed op.dst.rep

def expression? (op : IntOp) (x y : Expr) : Option Expr :=
  let a := Expr.cast (.fixed op.src) x
  let b := Expr.cast (.fixed op.rightRep) y
  let unsigned := Expr.cast (.fixed (Integer.wrapRep op.dst.rep))
  let u := unsigned a
  let v := unsigned b
  let distance := count (op.src.bits - 1) b
  let target := Expr.cast (.fixed op.dst.rep)
  match op.fn with
  | .set | .bits => some (target a)
  | .wrapAdd => some (target (.binary .add u v))
  | .wrapSub => some (target (.binary .sub u v))
  | .wrapMul => some (target (.binary .mul u v))
  | .band => some (.binary .band a b)
  | .bor => some (.binary .bor a b)
  | .xor => some (.binary .xor a b)
  | .shl => some (target (.binary .shl (.cast .u64 a) distance))
  | .shr => some (.binary .shr a distance)
  | .eq => some (.binary .eq a b)
  | .lt => some (.binary .lt a b)
  | .le => some (.binary .le a b)
  | _ => none

def block (dst : Place) (rhs : Expr) (yes : String) : Fragment :=
  ⟨[],[.assign (.outer dst) rhs],yes⟩

structure Certificate (h : Homes) (op : IntOp) (x y : Arg) (dst : Nat) (yes : String)
    (actual : Option Fragment) where
  args : Operands
  rhs : Expr
  inputs : h.operands x y dst = some args
  selected : expression? op args.left args.right = some rhs
  parsed : actual = some (block args.dst rhs yes)

def certify? (h : Homes) (op : IntOp) (x y : Arg) (dst : Nat) (yes : String)
    (actual : Option Fragment) : Option (Certificate h op x y dst yes actual) :=
  match inputs : h.operands x y dst with
  | none => none
  | some args =>
    match selected : expression? op args.left args.right with
    | none => none
    | some rhs =>
      if read : actual = some (block args.dst rhs yes) then some ⟨args,rhs,inputs,selected,read⟩ else none

end Vive.Core.Native.ScalarC.Plain
