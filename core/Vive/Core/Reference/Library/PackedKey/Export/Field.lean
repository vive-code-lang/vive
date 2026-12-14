-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Model

namespace Vive.Core.Reference.Library.PackedKey.Export
open Bytes.Lanes

def field (w : UInt64) (l : ByteLayout) := w >>> (Endian.bits (8-l.bytes)).toUInt64

theorem unsigned (w : UInt64) (l : ByteLayout) : field w l≤l.maxValue := by
  unfold field ByteLayout.maxValue Endian.bits
  rw [Nat.mul_comm 8]
  apply UInt64.le_iff_toNat_le.mpr
  simp only [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  refine Nat.le_trans (Nat.div_mul_le_self ..) ?_
  change w.toNat≤2^64-1
  have:=w.toNat_lt;omega

theorem digit (w : UInt64) (l : ByteLayout) (be : l.bigEndian=true ∨ l=.u8) (lt : j<l.bytes) :
    (field w l >>> (l.shiftAt j).toUInt64).toUInt8=bytes w j := by
  have small : l.bytes≤8 := by cases l <;>decide
  have shift_ : l.shiftAt j=Endian.bits (l.bytes-1-j) := by
    rcases be with be|eq
    · unfold ByteLayout.shiftAt;rw [if_pos be];rfl
    · subst l;change j<1 at lt;rw [show j=0 by omega];rfl
  rw [shift_,←asShift _ (by omega),field,right _ (by omega)]
  rw [show l.bytes-1-j+(8-l.bytes)=7-j by omega];rfl

theorem Request.emit (x : Request) (l : ByteLayout) (be : l.bigEndian=true ∨ l=.u8)
    (word_ : UInt64) (eq : ∀ j<l.bytes,bytes word_ j=x.k.octet (p+j)) :
    RepeatedStores.writeField x.target (x.after p) p (field word_ l) l=x.after (p+l.bytes) :=
  x.written _ _ fun j lt=>(digit word_ l be lt).trans (eq j lt)

theorem Request.cell (x : Request) (small : j<8) :
    bytes x.k.data.cells[i]! j=x.k.octet (8*i+j) := by
  rw [Key.octet,show (8*i+j)/8=i by omega,show (8*i+j)%8=j by omega]

end Vive.Core.Reference.Library.PackedKey.Export
