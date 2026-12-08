-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Scalar
import Vive.Core.RepeatedStoreBounds

/-! A packed field is written iff its whole width lies in writable storage
    and the unsigned payload fits that width. A rejected write
    preserves the entire memory and frame. -/
namespace Vive.Core.Reference.Library.Collection

namespace Packed
def fits (location : ByteView) (offset : Nat) (x : UInt64) (layout : ByteLayout) :=
  decide (offset+layout.bytes≤location.length ∧ x≤layout.maxValue ∧ location.external)
def written (location : ByteView) (offset : Nat) (x : UInt64) (layout : ByteLayout) (m : Memory) :=
  if fits location offset x layout then RepeatedStores.writeField location m offset x layout else m

theorem store {arg : Arg} (desc : readByteView slots dst = .ok v) (pos : readArg slots i = .ok j) (source : readArg slots arg = .ok x) :
    runOp pol slots m (.byteStore dst i arg layout) =
      .ok ⟨fits v j.toNat x layout,slots,written v j.toNat x layout m⟩ := by
  by_cases ext : v.external
  case neg =>
    rw [RepeatedStores.refused_immutable desc pos source ext]
    simp [fits,written,ext]
  by_cases yes : j.toNat + layout.bytes ≤ v.length ∧ x ≤ layout.maxValue
  · rw [RepeatedStores.run_store_field desc pos source yes.1 yes.2 ext]
    simp [fits,written,ext,yes]
  have failed : (decide (v.length < j.toNat + layout.bytes) || decide (layout.maxValue < x))=true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_cases size : j.toNat + layout.bytes ≤ v.length
    · right
      have ne : ¬x ≤ layout.maxValue := fun h => yes ⟨size,h⟩
      rw [UInt64.le_iff_toNat_le] at ne
      exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge ne)
    · left; omega
  simp only [runOp,desc,pos,source,bind,Except.bind,pure,Except.pure]
  simp only [failed,Bool.true_or,↓reduceIte]
  simp [fits,written,ext,yes]
end Packed

structure FieldWrite where
  target : Source
  offset : Scalar
  word : Scalar
  layout : ByteLayout
  deriving DecidableEq
def FieldWrite.view (w : FieldWrite) (r : Input) := Store.bytes (r.store w.target)
def FieldWrite.ready (w : FieldWrite) (r : Input) :=
  Packed.fits (w.view r) (index r w.offset) (evaluate r w.word) w.layout
def FieldWrite.apply (w : FieldWrite) (r : Input) (m : Memory) :=
  RepeatedStores.writeField (w.view r) m (index r w.offset) (evaluate r w.word) w.layout

end Vive.Core.Reference.Library.Collection
