-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Packed
import Vive.Core.Native.FloatingC.Block
import Vive.Core.Native.ObjectC.Machine.Rules

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Machine (Block)

/-- Raw transfers require the exact operand and destination. An import that can overflow must branch before writing. -/
def scalarBits (ctx : Scope) (y n : Nat) : Core.Op → Option Block
  | .scalar dst (.wordOfBool i) => do
    guard (ctx.cell .flag i)
    return .assign (← ctx.address dst) (.cast .u64 (.load (.outer (← ctx.home i)))) (C.label y)
  | .scalar dst (.bits f i) => do
    guard (ctx.scalar i (.fp f))
    return .assign (← ctx.address dst) (.load (.outer (← ctx.home i))) (C.label y)
  | .scalar dst (.neg prec i) => do
    guard (ctx.scalar dst (.fp prec) && Machine.mutable ctx dst && ctx.scalar i (.fp prec))
    let p ← ctx.home dst
    let src ← ctx.home i
    return .assign p (.binary .xor (.load (.outer src)) (FloatingC.signMask prec)) (C.label y)
  | .scalar dst op@(.fromBits prec a) => do
    guard (ctx.scalar dst (.fp prec) && Machine.mutable ctx dst)
    let p ← ctx.home dst
    let e ← ctx.words.arg a
    if ScalarInstr.canTakeFailure op then
      return .fragment ⟨[],[.branch (FloatingC.overflow e) (C.label n), .assign (.outer p) e],C.label y⟩
    return .assign p e (C.label y)
  | _ => none

def extra (bounds size : Bool) (ctx : Scope) (y n : Nat) : Block → Core.Op → Prop
  | .byte test t,.byteLoad dst src idx .u8 => Machine.byte bounds ctx dst src idx y n test t
  | .byte test t,.byteStore dst idx val .u8 =>
    t.success = C.label y ∧ (test.isSome → t.failure = some (C.label n)) ∧
      ctx.kind dst = .view 1 ∧ ctx.home dst = some t.view ∧ C.Objects.Machine.kind ctx.vars t.view = some "vv_mutbytes" ∧
      ctx.words.arg idx = some t.index ∧
      match t.action with
      | .store x => ctx.mixedWords.arg val = some x ∧ test = ViewC.writeTest bounds size t.toOperands.room x
      | .load _ => False
  | .packed t,op => fullField bounds size ctx t y n op
  | b, op => scalarBits ctx y n op = some b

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
