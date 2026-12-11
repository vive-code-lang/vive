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

set_option maxHeartbeats 0 in
theorem Matched.scalars (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveScalar d name dst inputs) := by
  unfold resolveScalar
  split
  case' isTrue =>
    split <;> try exact ensures_throw _
    apply through m.floating
    rintro ⟨i,p⟩ ⟨hi,ty⟩
  case' isFalse =>
    apply through m.floating
    rintro ⟨i,p⟩ ⟨hi,ty⟩
    tokenCases
  all_goals
    repeat' first
      | exact ensures_throw _
      | apply through m.floating; rintro ⟨_,_⟩ ⟨_,_⟩
      | resolvedTerm m
      | (split <;> try simp only [pure_bind])
      | apply (ensures_pure _).mpr
  all_goals apply operands
  all_goals try simp_all [Typing.Shape,Typing.Scalar]
  all_goals repeat' first | assumption | rfl | constructor
  exact Ne.symm (by assumption)

theorem Matched.lane (m : Matched d g) : Ensures (Typing.HasOperands g) (resolveLane d out op inputs) := by
  unfold resolveLane
  apply ensures_bind.mpr
  intro use _
  repeat' first | resolvedTerm m | apply (ensures_pure _).mpr
  apply operands
  all_goals repeat' first | assumption | rfl | constructor

end Vive.Core.Check.OperandScope
