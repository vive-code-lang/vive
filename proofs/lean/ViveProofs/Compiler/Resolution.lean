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
  simp only [hc, hd, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    checked, Bool.true_or, pure_bind] at h
  obtain ⟨d, domain, h⟩ := Result.bind_ok h
  by_cases count : (args.length == (if fn.unary then 1 else 2)) = true
  case neg => simp only [count, ↓reduceIte] at h; contradiction
  simp only [count, ↓reduceIte] at h
  by_cases cast : (fn == .cast) = true
  · have fnCast : fn = .cast := by cases fn <;> first | rfl | contradiction
    simp only [cast, ↓reduceIte] at h
    split at h <;> try contradiction
    obtain ⟨_, _, h⟩ := Result.bind_ok h
    obtain ⟨_, _, h⟩ := Result.bind_ok h
    obtain ⟨_, _, h⟩ := Result.bind_ok h
    cases h
    exact ⟨rfl, fun no => (no fnCast).elim⟩
  · simp only [cast, ↓reduceIte, pure_bind, domain] at h
    obtain ⟨_, eq, h⟩ := Result.bind_ok h
    cases eq
    obtain ⟨_, _, h⟩ := Result.bind_ok h
    cases h
    exact ⟨rfl, fun _ => rfl⟩

end ViveProofs.Compiler
