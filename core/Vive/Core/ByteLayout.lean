-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ByteLayout

/-! Byte layout names, shifts and representable buffer extents. -/
namespace Vive.Core

def ByteLayout.shiftAt (layout : ByteLayout) (offset : Nat) :=
  8 * (if layout.bigEndian then layout.bytes - 1 - offset else offset)

/-- The minimum admissible host length, when it is representable. -/
def byteExtent? (stop : Nat) : Option UInt64 :=
  if stop < UInt64.size then some stop.toUInt64 else none

theorem byteExtent?_fits (stop : Nat) (len : UInt64) :
    (∃ word, byteExtent? stop = some word ∧ word ≤ len) ↔ stop ≤ len.toNat := by
  by_cases fits : stop < UInt64.size
  · simp [byteExtent?, fits, UInt64.le_iff_toNat_le, Nat.mod_eq_of_lt fits]
  · have outside : ¬ stop ≤ len.toNat := by
      exact fun inside => fits (Nat.lt_of_le_of_lt inside len.toNat_lt)
    simp [byteExtent?, fits, outside]

def ByteLayout.literalEnd? (layout : ByteLayout) (offset : UInt64) : Option UInt64 :=
  byteExtent? (offset.toNat + layout.bytes)

theorem ByteLayout.literalEnd?_fits (layout : ByteLayout) (offset len : UInt64) :
    (∃ stop, layout.literalEnd? offset = some stop ∧ stop ≤ len) ↔
      offset.toNat + layout.bytes ≤ len.toNat := byteExtent?_fits _ _

end Vive.Core
