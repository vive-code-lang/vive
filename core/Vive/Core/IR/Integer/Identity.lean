-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Integer

namespace Vive.Core

/-- Reinterpreting a full-width register changes neither its bits nor control flow. -/
def IntOp.keepsWord (f : IntOp) : Bool :=
  (f.fn matches .set | .bits) && decide (f.src.width = .u64 ∧ f.dst.rep.width = .u64)

theorem IntOp.keptWord (f : IntOp) (h : f.keepsWord = true) (x y : UInt64) : f.eval x y = some x := by
  obtain ⟨fn,⟨src,w⟩,⟨⟨sign,d⟩,lo,hi⟩⟩ := f
  simp only [keepsWord,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,rfl,rfl⟩ := h
  cases fn <;> simp_all [IntOp.eval,IntRep.canonical,IntRep.encode_decode64]

end Vive.Core
