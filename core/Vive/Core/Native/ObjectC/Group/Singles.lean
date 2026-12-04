-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Packed

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Machine (Block)
open C.Scalar (Expr)

def plainByte (ctx : Scope) (test : Option Expr) (t : C.Views.Transfer) : Core.Op → Prop
  | .byteLoad dst src idx .u8 =>
    test = ViewC.readTest true t.toOperands.room ∧ ctx.kind src = .view 1 ∧ ctx.home src = some t.view ∧
    ctx.words.arg idx = some t.index ∧ (ctx.address dst).map C.Views.Transfer.Action.load = some t.action
  | .byteStore dst idx val .u8 =>
    ctx.kind dst = .view 1 ∧ ctx.home dst = some t.view ∧ C.Objects.Machine.kind ctx.vars t.view = some "vv_mutbytes" ∧
      ctx.words.arg idx = some t.index ∧
      match t.action with
      | .store x => ctx.words.arg val = some x ∧ test = ViewC.writeTest true true t.toOperands.room x
      | .load _ => False
  | _ => False

instance : Decidable (plainByte ctx test t op) := by
  unfold plainByte; split <;> first | infer_instance | (split <;> infer_instance)

def extra (ctx : Scope) (y n : Nat) : Block → Core.Op → Prop
  | .byte test t,op => t.success = C.label y ∧ t.failure = some (C.label n) ∧ plainByte ctx test t op
  | .assign p (.cast ty (.load (.outer src))) label, .scalar dst (.wordOfBool i) =>
    ty = .u64 ∧ ctx.address dst = some p ∧ ctx.cell .flag i ∧ ctx.home i = some src ∧ label = C.label y
  | _,_ => False

instance : Decidable (extra ctx y n body op) := by unfold extra; split <;> infer_instance

end Vive.Core.Native.ObjectC.Group
