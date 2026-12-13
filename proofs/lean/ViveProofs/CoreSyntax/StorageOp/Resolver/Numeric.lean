-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Checked
import ViveProofs.CoreSyntax.StorageOp.Lane
import ViveProofs.CoreSyntax.StorageOp.Floating.Checked

/-! Numeric resolution for precisely the integer, lane and
    floating operand spellings and selected result types. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core
open Check (OperandScope resolveOp)

theorem Floating.prefix (h : Floating.Accepted s key d args op) : Prefix "fp." key := by
  rcases h with ⟨_,h⟩ | ⟨_,fn,tag,_⟩
  case inr =>
    unfold FloatFn.ofName? at tag
    split at tag <;> cases tag <;> decide
  unfold Floating.Meaning at h
  split at h
  · subst key; decide
  obtain ⟨_,_,_,e⟩ := h
  revert e
  opcode_cases Floating.Expression on key
  all_goals intro hit
  all_goals first | decide | exact False.elim hit

namespace Resolver

inductive Numeric (s : OperandScope) : List String → Op → Prop
  | integer (h : Integer.Accepted s fn d args op) : Numeric s (Integer.spelling fn::d::args) op
  | lane (h : Lane.Meaning s fn d args op) : Numeric s (fn.spelling::d::args) op
  | float (h : Floating.Accepted s key d args op) : Numeric s (key::d::args) op

theorem Numeric.read (h : Numeric s ws op) : resolveOp p s ws = .ok op := by
  cases h with
  | integer e => exact (Integer.checked_iff _).mpr e
  | lane e => exact (Lane.checked_iff _).mpr e
  | float e => exact (Floating.checked_iff (Floating.prefix e)).mpr e

theorem Numeric.lexical_on (names : NamesOn s ws) (h : Numeric s ws op) : Form ws := by
  cases h with
  | integer e => exact ⟨integerOps,by simp [sections,moreOps],Integer.lexical_on names e⟩
  | lane e => exact ⟨laneOps,by simp [sections,moreOps],Lane.lexical_on names e⟩
  | float e => exact ⟨floatOps,by simp [sections,moreOps],Floating.Accepted.lexical_on names e⟩

theorem Numeric.lexical (names : Names s) (h : Numeric s ws op) : Form ws :=
  Numeric.lexical_on (names.on _) h

end Resolver
end ViveProofs.CoreSyntax.StorageOp
