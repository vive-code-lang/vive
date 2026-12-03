-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Control
import Vive.Core.Native.ViewC.Rules

/-! The loop dispatch computes a trip estimate from the same two
    operands that the source reads at the head of the loop. -/
namespace Vive.Core.Native.ViewC.Group
open C.Scalar (Expr)

def estimate (limit cursor : Expr) := Expr.cond (.binary .gt limit cursor) (.binary .sub limit cursor) (.literal .int 0)

def ready (vars : C.Views.Vars) : Instr → Expr → Prop
  | .step (.cmp _ a b) ..,e@(.cond (.binary .gt limit cursor) ..) =>
    e = estimate limit cursor ∧ vars.all (·.name != "laps") ∧
      ((ViewC.reads vars a cursor ∧ ViewC.reads vars b limit) ∨
       (ViewC.reads vars a limit ∧ ViewC.reads vars b cursor))
  | _,_ => False

instance : Decidable (ready vars ins count) := by unfold ready; split <;> infer_instance
end Vive.Core.Native.ViewC.Group
