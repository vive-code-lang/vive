-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Model
import Vive.Core.Reference.Library.Bytes.Paint
import Vive.Core.CopyBytes.Fields

/-! A field is the base-256 encoding of an unsigned word in the
    specified endianness. These laws relate the physical updates
    for every layout to the sequence of digits in the edited view. -/
namespace Vive.Core.Reference.Library.ByteIO

namespace Field
open Interleaving (valid)
variable {l : ByteLayout}
def order (l : ByteLayout) := if l.bigEndian then Endian.Format.big else .little
def window (v : ByteView) (offset : Nat) (layout : ByteLayout) :=
  {v with start:=v.start+offset,length:=layout.bytes}
theorem range (x : UInt64) (l : ByteLayout) : x ≤ l.maxValue ↔ x.toNat < Endian.radix l.bytes := by
  have cap : l.maxValue.toNat+1=Endian.radix l.bytes := by cases l <;> decide
  rw [UInt64.le_iff_toNat_le,←cap]; omega
theorem covered (h : Bytes.Backed m v) (i : Nat) (fit : i + l.bytes ≤ v.length) :
    valid m (window v i l) := by
  have pos : 0 < l.bytes := by cases l <;> decide
  obtain ⟨inside,bound,live⟩ := h.nonempty (i:=i) (by omega)
  refine ⟨inside,?_,live⟩
  change v.start+i+l.bytes ≤ m.regions[v.region]!.size
  omega
def encoded (l : ByteLayout) (x : UInt64) := Endian.encode (order l) x.toNat l.bytes
def decoded (l : ByteLayout) (v : ByteView) (m : Memory) (i : Nat) :=
  Endian.decode (order l) (Bytes.byte m (window v i l)) l.bytes
private def lane (l : ByteLayout) (x : UInt64) (k : Nat) := (x >>> (l.shiftAt k).toUInt64).toUInt8
private theorem significance (l : ByteLayout) (k : Nat) :
    l.shiftAt k=Endian.bits (Endian.index (order l) l.bytes k) := by
  cases l <;> rfl
theorem digit (l : ByteLayout) (x : UInt64) (hit : k < l.bytes) : lane l x k=encoded l x k := by
  have bound : l.bytes ≤ 8 := by cases l <;> decide
  rw [lane,significance,←Bytes.Lanes.asShift x (Nat.lt_of_lt_of_le (Endian.inside _ hit) bound)]; rfl
theorem extracted (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout) (k : Nat) (hit : k < l.bytes) :
    encoded l (v.wordAt m i l) k = Bytes.byte m (window v i l) k := by
  rw [←digit l _ hit]
  exact CopyBytes.lane_roundtrip v m i k l hit
theorem decode (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout) : (v.wordAt m i l).toNat=decoded l v m i := by
  have bound := (range _ _).mp (CopyBytes.value_fits v m i l)
  exact (Endian.decode_encode _ bound).symm.trans (Endian.congr_decode _ (extracted v m i l))
theorem edit (h : Bytes.Backed m v) (i : Nat) (fit : i+l.bytes≤v.length) (ext : v.external) (x : UInt64) :
    Bytes.Edited (window v i l) m (RepeatedStores.writeField v m i x l) (encoded l x) := by
  have on := covered h i fit
  have paint := Bytes.painted (.inr on) ext (lane l x)
  rw [Bytes.paint_array] at paint
  exact paint.agrees (fun _ lt => digit l x lt)
theorem read_after_write (h : Bytes.Backed m v) (i : Nat) (fit : i+l.bytes≤v.length) (ext : v.external) (small : x≤l.maxValue) :
    v.wordAt (RepeatedStores.writeField v m i x l) i l = x := by
  rw [←UInt64.toNat_inj,decode,decoded]
  exact (Endian.congr_decode _ (edit h i fit ext x).atIndex).trans (Endian.decode_encode _ ((range ..).mp small))
theorem write_after_read (h : Bytes.Backed m v) (i : Nat) (fit : i+l.bytes≤v.length) :
    RepeatedStores.writeField v m i (v.wordAt m i l) l = m := by
  by_cases ext : v.external
  · exact ((edit h i fit ext _).agrees (extracted v m i l)).unchanged
  simp only [RepeatedStores.writeField,ByteRegion.set_readonly ext]
end Field

end Vive.Core.Reference.Library.ByteIO
