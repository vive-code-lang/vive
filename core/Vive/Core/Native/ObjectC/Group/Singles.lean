-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Packed
import Vive.Core.Native.ObjectC.Machine.Rules

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Machine (Block)

def extra (bounds size : Bool) (ctx : Scope) (y n : Nat) : Block → Core.Op → Prop
  | .byte test t,.byteLoad dst src idx .u8 =>
    (test.isSome → t.failure = some (C.label n)) ∧ Machine.byte ctx dst src idx y t ∧
      test = ViewC.readTest bounds t.toOperands.room
  | .byte test t,.byteStore dst idx val .u8 =>
    t.success = C.label y ∧ (test.isSome → t.failure = some (C.label n)) ∧
      ctx.kind dst = .view 1 ∧ ctx.home dst = some t.view ∧ C.Objects.Machine.kind ctx.vars t.view = some "vv_mutbytes" ∧
      ctx.words.arg idx = some t.index ∧
      match t.action with
      | .store x => ctx.mixedWords.arg val = some x ∧ test = ViewC.writeTest bounds size t.toOperands.room x
      | .load _ => False
  | .packed t,op => fullField bounds size ctx t y n op
  | .assign p (.cast ty (.load (.outer src))) label, .scalar dst (.wordOfBool i) =>
    ty = .u64 ∧ ctx.address dst = some p ∧ ctx.cell .flag i ∧ ctx.home i = some src ∧ label = C.label y
  | .assign p (.load (.outer src)) label, .scalar dst (.bits f i) =>
    ctx.address dst = some p ∧ ctx.scalar i (.fp f) ∧ ctx.home i = some src ∧ label = C.label y
  | _,_ => False

instance : Decidable (extra bounds size ctx y n body op) := by
  unfold extra; split <;> first | infer_instance | (split <;> infer_instance)

/-- Resolve the actual pointer, layout, operand and status test.
    Omitting a test requires a bound derived from the selected
    root's incoming windows or an intraprocedural analysis. -/
abbrev permitted (plan : ViewC.Group.AccessPlan p root q) (ctx : Scope) (pc : Nat) (t : Block)
    (y n : Nat) (op : Core.Op) :=
  ∃ bounds size, extra bounds size ctx y n t op ∧
    (bounds = false → plan.position pc op) ∧ (size = false → plan.fits pc op)

end Vive.Core.Native.ObjectC.Group
