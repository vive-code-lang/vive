-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Wrap

/-! Unsigned equality on range-checked indices is ordinary natural
    equality, including at zero and the last physical slot. -/
namespace Vive.Core.Reference.Library.WordDeque

theorem equals {a b : Nat} (ha : a < UInt64.size) (hb : b < UInt64.size) :
    IR.Cmp.eq.eval a.toUInt64 b.toUInt64 = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [IR.Cmp.eval,beq_iff_eq,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' ha,
    UInt64.toNat_ofNat_of_lt' hb,decide_eq_true_eq]

theorem isZero {n : Nat} (fit : n < 2^64) : IR.Cmp.eq.eval n.toUInt64 0 = decide (n = 0) :=
  equals fit (by decide)

end Vive.Core.Reference.Library.WordDeque
