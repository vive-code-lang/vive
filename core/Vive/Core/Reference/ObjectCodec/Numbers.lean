-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Bits

namespace Vive.Core.Reference.ObjectCodec
theorem intWord_nat (x : Int) : ((intWord x).toNat : Int) = x % 2^64 := by
  change ((x % 2^64).toNat % 2^64 : Nat) = x % 2^64
  omega

theorem decoded (r : IntRep) (raw : UInt64) : r.lower ≤ r.decode raw ∧ r.decode raw ≤ r.upper := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> simp [IntRep.decode, IntRep.lower, IntRep.upper, IntRep.bits, IR.WordWidth.bits] <;> omega

/-- Storing a representable integer writes its low bytes. Decoding
    those bytes recovers its signed or unsigned mathematical value. -/
theorem integer (r : IntRep) (x : Int) (lo : r.lower ≤ x) (hi : x ≤ r.upper) :
    r.decode (low (intWord x) (r.bits / 8)) = x := by
  have norm := intWord_nat x
  rw [IntRep.decode, low_nat]
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> simp [IntRep.lower, IntRep.upper, IntRep.bits, IR.WordWidth.bits] at lo hi ⊢ <;> omega

theorem octet (x : Int) (lo : 0 ≤ x) (hi : x < 256) : (intWord x).toUInt8.toUInt64 = intWord x := by
  have norm := intWord_nat x
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  omega

theorem size_le (ty : Ty) : (ObjectShape.scalar ty).layout.size ≤ 8 := by
  rw [ObjectShape.layout.eq_def]
  dsimp only
  split <;> try decide
  cases w : (ty.intDomain?.getD .word).rep.width <;> simp [IntRep.bits, IR.WordWidth.bits, w]

/-- The logical value keeps the stored integer's low bit pattern
    through sign extension and canonical word transport. -/
theorem pattern (r : IntRep) (raw : UInt64) :
    low (intWord (r.decode raw)) (r.bits/8) = low raw (r.bits/8) := by
  apply UInt64.toNat_inj.mp
  rw [low_nat, low_nat]
  have small := UInt64.toNat_lt raw
  have norm := intWord_nat (r.decode raw)
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> simp [IntRep.decode, IntRep.lower, IntRep.bits, IR.WordWidth.bits] at norm ⊢ <;> omega

end Vive.Core.Reference.ObjectCodec
