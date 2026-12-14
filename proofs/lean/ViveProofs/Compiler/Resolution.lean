-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Generic

namespace ViveProofs.Compiler
open Vive.Core CoreSyntax.StorageOp.Integer

/-- In the checked family only a conversion can read another representation.
    The resolver obtains the remaining operations' operands from the same
    typed domain as the destination. -/
theorem resolved_same (h : Check.typedInteger scope fn out args = .ok (.scalar i (.integer op x y)))
    (checked : fn.checked) :
    op.fn = fn ∧ (op.fn ≠ .cast → op.src = op.dst.rep) := by
  have hc : fn.compares = false := by cases fn <;> first | rfl | contradiction
  have hd : (fn == .bits) = false := by cases fn <;> first | rfl | contradiction

  rcases typed_iff.mp h with (⟨dst,d,t,rep,_,target,choice,src,_,inputs⟩ | cast) | general
  · obtain ⟨_,_,_,eq⟩ := arguments_iff.mpr inputs
    cases eq
    refine ⟨rfl, fun different => ?_⟩
    have cast : (fn == .cast) = false := by cases fn <;> first | rfl | contradiction
    have origin := source_iff.mpr choice
    simp only [Check.integerSource, hc, hd, cast, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at origin
    cases origin
    have domain := result_iff.mpr target
    simp only [Check.integerTarget, hc, Bool.false_eq_true, ↓reduceIte] at domain
    split at domain <;> try contradiction
    cases Except.ok.inj ((domain_iff.mpr src).symm.trans domain)
    rfl
  · simp [FromFloat] at cast
  · simp [Open] at general

end ViveProofs.Compiler
