-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Fields
import Vive.Core.CopyBytes.Writes
import Vive.Core.Reference.ByteRegion
import ViveProofs.Arithmetic.Representation

namespace ViveProofs.Objects


open Vive.Core Reference

namespace Scalar

def field : IR.WordWidth → ByteLayout
  | .u8 => .u8
  | .u16 => .u16le
  | .u32 => .u32le
  | .u64 => .u64le

theorem field_size (w) : (field w).bytes = w.bits / 8 := by cases w <;> decide

def format (t : Ty) : ByteLayout :=
  match t with
  | .fp .binary32 => .u32le
  | .fp .binary64 => .u64le
  | .boolean => .u8
  | _ => field (t.intDomain?.getD .word).rep.width

abbrev width (t : Ty) := (format t).bytes

theorem size (t : Ty) : (ObjectShape.scalar t).layout.size = width t := by
  rw [ObjectShape.layout.eq_def]
  unfold width format
  dsimp only
  split <;> first | rfl | (split <;> first | contradiction | exact (field_size _).symm)

theorem little (t : Ty) : (format t).bigEndian = false := by
  unfold format
  split <;> first | rfl | unfold field; split <;> rfl

theorem bounded (t : Ty) : width t ≤ 8 := by cases e : format t <;> simp [width,e,ByteLayout.bytes]

def lane (bits : UInt64) (k : Nat) := (bits >>> (8*k).toUInt64).toUInt8

def gather (n : Nat) (data : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut bits : UInt64 := 0
  for i in [:n] do
    bits := bits ||| (data[off+i]!.toUInt64 <<< (8*i).toUInt64)
  return bits

def unpack (t : Ty) (bits : UInt64) : Option Value := do
  match t with
  | .fp p => return .fp p (BitVec.ofNat p.width bits.toNat)
  | .boolean => guard (bits ≤ 1); return .word bits
  | _ =>
    let d ← t.intDomain?
    let value := d.rep.decode bits
    guard (d.contains value)
    return integerValue d (intWord value)

def raw : Value → UInt64
  | .word w => w | .octet x => x.toUInt64 | .fp _ x => x.toNat.toUInt64 | _ => 0

theorem read (t : Ty) (bs : ByteArray) (off : Nat) :
    readObject (.scalar t) bs off = unpack t (gather (width t) bs off) := by
  rw [readObject.eq_def,size]
  cases f : format t <;>
    simp [width,f,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure,gather,unpack] <;> rfl

theorem write (t : Ty) (bs : ByteArray) (off : Nat) (v : Value) :
    writeObject (.scalar t) bs off v = CopyBytes.writeBytes bs off (lane (raw v)) (width t) := by
  rw [writeObject.eq_def,size]
  cases e : format t <;>
    simp [CopyBytes.writeBytes,width,e,ByteLayout.bytes,Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure,lane,raw] <;>
    cases v <;> rfl

private theorem packed (l : ByteLayout) (le : l.bigEndian = false) (bs : ByteArray) (off : Nat) :
    gather l.bytes bs off = (ByteView.mk (.stored 0) off 0).wordAt {regions := #[bs]} 0 l := by
  cases l <;> first | contradiction |
    simp [gather,ByteView.wordAt,ByteLayout.bytes,ByteLayout.shiftAt,ByteLayout.bigEndian,
      Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,pure]

theorem gather_lane (t : Ty) (bs : ByteArray) (off : Nat) (inside : k < width t) :
    lane (gather (width t) bs off) k = bs[off+k]! := by
  rw [show gather (width t) bs off = _ from packed _ (little t) bs off]
  have same := CopyBytes.lane_roundtrip (ByteView.mk (.stored 0) off 0) {regions := #[bs]} 0 k (format t) inside
  simpa [ByteLayout.shiftAt,little,lane] using same

end Scalar

end ViveProofs.Objects
