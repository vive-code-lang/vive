-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout

/-! The endian and width of each byte layout are fixed by its
    notation. Its end offset must be representable by a word. -/
namespace ViveProofs.CoreSyntax.Physical.Bytes
open Vive.Core (ByteLayout)

theorem layout_roundtrip (layout : ByteLayout) : ByteLayout.parse layout.spelling = .ok layout := by
  cases layout <;> rfl

theorem layout_iff : ByteLayout.parse t = .ok layout ↔ t = layout.spelling := by
  constructor
  · intro h; unfold ByteLayout.parse at h; split at h <;> cases h <;> rfl
  · rintro rfl; exact layout_roundtrip layout

theorem layout_plain (layout : ByteLayout) : ':' ∉ layout.spelling.toList ∧ '@' ∉ layout.spelling.toList := by
  cases layout <;> decide

theorem layout_width (layout : ByteLayout) : 0 < layout.bytes ∧ layout.bytes ≤ 8 := by
  cases layout <;> decide

theorem end_value : ByteLayout.literalEnd? layout offset = some stop ↔ offset.toNat + layout.bytes = stop.toNat := by
  unfold ByteLayout.literalEnd? Vive.Core.byteExtent?
  split
  · rename_i fits
    simp only [Option.some.injEq]
    constructor
    · intro e
      rw [←e,Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt fits]
    · intro h
      rw [h]
      simp
  · rename_i wide
    simp only [reduceCtorEq,false_iff]
    intro e
    exact wide (e ▸ stop.toNat_lt)

end ViveProofs.CoreSyntax.Physical.Bytes
