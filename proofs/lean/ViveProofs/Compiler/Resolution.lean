-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Integer

namespace ViveProofs.Compiler
open Vive.Core

/-- In the checked family only a conversion can read another representation.
    The resolver obtains the remaining operations' operands from the same
    typed domain as the destination. -/
theorem resolved_same (h : Check.resolveInteger scope fn out args = .ok (.scalar i (.integer op x y)))
    (checked : fn.checked) :
    op.fn = fn ∧ (op.fn ≠ .cast → op.src = op.dst.rep) := by
  have hc : fn.compares = false := by cases fn <;> first | rfl | contradiction
  have hd : (fn == .bits) = false := by cases fn <;> first | rfl | contradiction
  unfold Check.resolveInteger at h
  obtain ⟨dst, _, h⟩ := Result.bind_ok h
  obtain ⟨d, domain, h⟩ := Result.bind_ok h
  by_cases count : (args.length == (if fn.unary then 1 else 2)) = true
  case neg => simp only [count, ↓reduceIte] at h; contradiction
  simp only [count, checked, Bool.true_or, ↓reduceIte, pure_bind] at h
  obtain ⟨src, origin, h⟩ := Result.bind_ok h
  cases float_ : fn.floatSource? src with
  | some =>
    simp only [float_] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
  | none =>
    simp only [float_] at h
    obtain ⟨rep, found, h⟩ := Result.bind_ok h
    obtain ⟨_, _, h⟩ := Result.bind_ok h
    cases h
    refine ⟨rfl, fun different => ?_⟩
    have cast : (fn == .cast) = false := by cases fn <;> first | rfl | contradiction
    simp only [Check.integerSource, hc, hd, cast, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at origin
    cases origin
    simp only [Check.integerTarget, hc, Bool.false_eq_true, ↓reduceIte] at domain
    split at domain <;> try contradiction
    cases Except.ok.inj (found.symm.trans domain)
    rfl

end ViveProofs.Compiler
