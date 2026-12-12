-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word
import Vive.ScopedTraversal

/-! Arithmetic obligation for the experimental width-one, one-join selector.
    The model uses unbounded naturals; the emitted Core uses unsigned words.
    No assertion here links a parser, a native binary or a particular schedule. -/
namespace Vive.ScopedTraversal.OneJoin

open Vive.Core.IR

private theorem chunks_one (n : Nat) : chunkCount n 1 = n := by
  cases n <;> simp [chunkCount]

/-- `shr mid len 1` is the Plan's width-one cut, including the high-bit lengths. -/
theorem midpoint (len : UInt64) : (Bin.eval .shr len 1).toNat = cut len.toNat 1 := by
  change (len >>> (1 : UInt64)).toNat = _
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, cut, cutWith, chunks_one]

/-- `sub tail len mid` gives the mathematical remainder without borrowing. -/
theorem rightExtent (len : UInt64) :
    (Bin.eval .sub len (Bin.eval .shr len 1)).toNat = len.toNat - cut len.toNat 1 := by
  have le : Bin.eval .shr len 1 <= len := by
    rw [UInt64.le_iff_toNat_le, midpoint]
    simp [cut, cutWith, chunks_one, Nat.div_le_self]
  exact (UInt64.toNat_sub_of_le _ _ le).trans (by rw [midpoint])

/-- A walk over a checked subrange cannot wrap its logical index or its cursor.
    This applies to the left, right and serial walks. The final cursor may be
    the extent; it is not a visit. No assumption that the high bit is zero. -/
theorem walkStep (len base extent offset : UInt64)
    (within : base.toNat + extent.toNat <= len.toNat) (visit : offset < extent) :
    (Bin.eval .add base offset).toNat = indexWith Nat.add base.toNat offset.toNat /\
    (Bin.eval .add offset 1).toNat = offset.toNat + 1 := by
  have size : len.toNat < 2^64 := len.toNat_lt_size
  have inside : offset.toNat < extent.toNat := visit
  constructor
  · exact (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt (by omega))
  · change (offset + 1).toNat = _
    rw [UInt64.toNat_add]
    change (offset.toNat + 1) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)

end Vive.ScopedTraversal.OneJoin
