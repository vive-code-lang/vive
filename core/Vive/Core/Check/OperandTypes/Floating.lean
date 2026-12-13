-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.Resolve.Scalar

namespace Vive.Core.Check.OperandScope
open Result

theorem Matched.floating (m : Matched d g) : Ensures (fun (i,p) => Typed g i (.fp p)) (d.float name) := by
  unfold OperandScope.float
  apply through m.checkedIndex
  rintro i ⟨hi,_⟩
  simp only [m.ty]
  split
  · apply (ensures_pure _).mpr
    exact ⟨hi,by assumption⟩
  exact ensures_throw _

private theorem branches {p : Prop} [Decidable p] {a b : Result α}
    (yes : Ensures Q a) (no : Ensures Q b) : Ensures Q (if p then a else b) := by
  split <;> assumption

/-- Bit extraction reads the input precision. All other opcodes read
    the result precision before matching the operands. Keep the outer
    conditional separate so Lean only expands that token matcher once. -/
macro "scalarCases " read:tactic : tactic => `(tactic| (
  unfold resolveScalar
  apply branches
  case' yes =>
    split <;> try exact ensures_throw _
    $read
  case' no =>
    $read
    tokenCases
))

theorem Matched.scalars (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveScalar d name dst inputs) := by
  scalarCases (apply through m.floating; rintro ⟨i,p⟩ ⟨hi,ty⟩)
  all_goals typedReads m
    (OperandScope.float => apply through m.floating; rintro ⟨_,_⟩ ⟨_,_⟩)
  all_goals try split
  all_goals operandShape
  all_goals repeat' first | assumption | rfl | constructor
  all_goals simp_all only [Typing.Shape,Typing.Scalar,beq_iff_eq]
  exact Ne.symm (by assumption)

theorem Matched.lane (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveLane d out op inputs) := by
  unfold resolveLane
  apply ensures_bind.mpr
  intro use _
  typedReads m
  operandShape
  all_goals repeat' first | assumption | rfl | constructor

end Vive.Core.Check.OperandScope
