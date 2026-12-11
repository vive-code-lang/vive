-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.FieldSlice.Packing

/-! Packed literal fragments used when the destination has room for
    the complete write. Each fragment is a little-endian Core field. -/
namespace Vive.Compiler.Correspondence.Framed
open Core.FieldSlice (packLE pack_drop pack_lt)

structure Chunk where
  layout : Core.ByteLayout
  data : List UInt8
  width : data.length = layout.bytes
  little : layout.bigEndian = false

def chunks : List UInt8 → List Chunk
  | a :: b :: c :: d :: e :: f :: g :: h :: tail =>
    ⟨.u64le, [a, b, c, d, e, f, g, h], rfl, rfl⟩ :: chunks tail
  | a :: b :: c :: d :: tail => ⟨.u32le, [a, b, c, d], rfl, rfl⟩ :: chunks tail
  | a :: b :: tail => ⟨.u16le, [a, b], rfl, rfl⟩ :: chunks tail
  | [x] => [⟨.u8, [x], rfl, rfl⟩]
  | [] => []

theorem chunks_bytes (xs : List UInt8) : (chunks xs).flatMap Chunk.data = xs := by
  fun_induction chunks xs <;> simp [chunks, *]

theorem chunks_width (xs : List UInt8) :
    ((chunks xs).map (fun x => x.layout.bytes)).sum = xs.length := by
  have h := congrArg List.length (chunks_bytes xs)
  simpa only [List.length_flatMap, Chunk.width] using h

def Chunk.payload (c : Chunk) := packLE c.data

private theorem Chunk.fits (c : Chunk) : c.data.length ≤ 8 := by
  rw [c.width]
  cases c.layout <;> decide

theorem Chunk.payload_lt (c : Chunk) : c.payload < 2^64 := by
  have cap : 256^8 = 2^64 := by decide
  rw [← cap]
  exact Nat.lt_of_lt_of_le (pack_lt c.data) (Nat.pow_le_pow_right (by decide) c.fits)

/-- The shift and truncation used by the typed byte store produce the
    original literal byte at every lane. -/
theorem Chunk.lane (c : Chunk) (j : Nat) (inside : j < c.data.length) :
    (c.payload.toUInt64 >>> (c.layout.shiftAt j).toUInt64).toUInt8 = c.data[j] := by
  have lt := c.fits
  have shift : 8*j < 64 := by omega
  have shiftWord : 8*j < 2^64 := by omega
  have scale : 2^(8*j) = 256^j := by rw [Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  simp only [Core.ByteLayout.shiftAt, c.little, Bool.false_eq_true, ↓reduceIte,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  rw [UInt64.toNat_ofNat_of_lt' c.payload_lt, UInt64.toNat_ofNat_of_lt' shiftWord,
    Nat.mod_eq_of_lt shift, Nat.shiftRight_eq_div_pow, scale, payload,
    pack_drop _ (by omega), List.drop_eq_getElem_cons inside, packLE]
  have sm := UInt8.toNat_lt_size c.data[j]
  change _ < 256 at sm
  omega

end Vive.Compiler.Correspondence.Framed
