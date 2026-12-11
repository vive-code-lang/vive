-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.Resolve.Word

/-! Word operands have declared word type. The two result names of
    `divmod` resolve to distinct slots. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem Matched.visible (m : Matched d g) : Ensures (fun i => i < g.slots.size ∧ g.ty i = t ∧ (d.slot i).name = n)
    (d.typed n t) := by
  unfold Ensures
  intro i hit
  exact ⟨(m.typed hit).1,(m.typed hit).2,(m.index (typed_index hit)).2⟩

theorem Matched.wordOp (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveWordOp d words) := by
  opcodeCases resolveWordOp
  all_goals typedReads m
  all_goals operandShape
  all_goals repeat' first | assumption | rfl | constructor

theorem Matched.primitiveWord (m : Matched d g) :
    Ensures (Typing.HasOperands g) (resolvePrimitiveWord d words) := by
  opcodeCases resolvePrimitiveWord
  case fallback => exact m.wordOp
  case divmod =>
    typedReads m (OperandScope.typed => apply through m.visible; rintro _ ⟨_,_,_⟩)
    operandShape
    exact ⟨by assumption,by assumption,by intro eq; simp_all⟩
  all_goals typedReads m
  all_goals operandShape
  all_goals assumption

end Vive.Core.Check.OperandScope
