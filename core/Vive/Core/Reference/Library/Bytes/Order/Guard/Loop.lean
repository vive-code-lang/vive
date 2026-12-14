-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Model

/-! The primitive comparison tests byte views for equal length
    and identical residents at all relative offsets. It has the
    same predicate as the lexicographic comparison worker. -/
namespace Vive.Core.Reference.Library.Bytes.Order.Guard

def same (p : Pair) := decide (p.order=1)
theorem same_iff (p : Pair) : same p ↔ p.left.length=p.right.length ∧ ∀ i<p.common,p.a i=p.b i := by
  rw [same,decide_eq_true_eq,Pair.equal_iff]

theorem result (p : Pair) (a : liveAt s i=.ok (.byteView p.left)) (b : readByteView s j=.ok p.right) :
    equalViewValues s p.memory i j=.ok (same p) := by
  simp only [equalViewValues,a,b,bind,Except.bind,pure,Except.pure,Except.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [same_iff]
  simp only [ByteView.sameBytes,Bool.and_eq_true,beq_iff_eq,Nat.all_eq_finRange_all,List.all_eq_true]
  by_cases h : p.left.length = p.right.length
  · simp [Pair.common,←h,Pair.a,Pair.b,byte,List.finRange,Fin.forall_iff]
  · simp [h]

end Vive.Core.Reference.Library.Bytes.Order.Guard
