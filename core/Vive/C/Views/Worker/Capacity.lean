-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Tiling.Limits

/-! Additional per-operand capacity tests of an ordered loop. A
    view can have an initial byte offset and a stride. The optional
    offset is checked before subtraction in the unsigned expression. -/
namespace Vive.C.Views.Capacity
open Scalar (Expr Place)
open Counted (constant)

structure Test where
  view : Place
  offset : Option UInt64
  stride : UInt64
  deriving Repr, DecidableEq

def Test.start (c : Test) := (c.offset.getD 0).toNat

def Test.exprFor (c : Test) (bound : Expr) : Expr :=
  let room := Tiling.extent c.view
  let enough := fun k => Expr.binary .le bound (.binary .div k (constant c.stride))
  match c.offset with
  | none => enough room
  | some x => .andAlso (.binary .ge room (constant x)) (enough (.binary .sub room (constant x)))

def Test.pattern? : Expr → Option (Expr × Test)
  | .binary .le limit (.binary .div (.load (.outer (.field v "len"))) (.literal _ step)) =>
    some (limit,⟨v,none,step.toNat.toUInt64⟩)
  | .andAlso (.binary .ge (.load (.outer (.field v "len"))) (.literal _ k))
      (.binary .le limit (.binary .div _ (.literal _ step))) =>
    some (limit,⟨v,some k.toNat.toUInt64,step.toNat.toUInt64⟩)
  | _ => none

end Vive.C.Views.Capacity
