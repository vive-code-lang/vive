-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Scalar

namespace ViveProofs.Objects


open Vive.Core Reference

namespace Scalar

private theorem integer_low (d : IntDomain) (w : UInt64) :
    (raw (integerValue d w)).toNat % 2^d.rep.bits = w.toNat % 2^d.rep.bits := by
  unfold integerValue
  split
  · rename_i octet
    have eq : d = IntDomain.octet := by simpa using octet
    subst d
    simp [raw,IntDomain.octet,IntDomain.full,IntRep.bits,IR.WordWidth.bits]
  · rfl

private theorem decoded_equal (rep : IntRep) (x y : UInt64) (same : rep.decode x = rep.decode y) :
    x.toNat % 2^rep.bits = y.toNat % 2^rep.bits := by
  have a := x.toNat_lt
  have b := y.toNat_lt
  obtain ⟨signed,width_⟩ := rep
  cases signed <;> cases width_ <;>
    simp [IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits] at * <;> omega

private theorem decode_low (rep : IntRep) (w : UInt64) :
    (intWord (rep.decode w)).toNat % 2^rep.bits = w.toNat % 2^rep.bits := by
  apply decoded_equal
  apply Arithmetic.decode_exact
  rw [Arithmetic.decode_eq]
  exact Arithmetic.represent_range _ _

private theorem integer_bytes (ty : Ty) (d : IntDomain) (domain : ty.intDomain? = some d) :
    8*width ty = d.rep.bits := by
  have size_ : 8 * (field d.rep.width).bytes = d.rep.bits := by
    unfold IntRep.bits; cases d.rep.width <;> decide
  unfold width format
  split <;> first | contradiction | simpa [domain] using size_

theorem unpack_low {t : Ty} (found : unpack t bits = some v) :
    (raw v).toNat % 2^(8*width t) = bits.toNat % 2^(8*width t) := by
  unfold unpack at found
  split at found
  · rename_i p
    cases found
    have fit := bits.toNat_lt
    cases p <;> simp [raw,width,format,ByteLayout.bytes,Vive.IEEE.Precision.width,Vive.IEEE.Precision.exponentBits,Vive.IEEE.Precision.fractionBits] <;> omega
  · by_cases valid : bits ≤ 1 <;> simp [guard,failure,valid] at found
    subst v
    rfl
  · cases domain : t.intDomain? with
    | none => simp [domain] at found
    | some d =>
      by_cases ok : d.contains (d.rep.decode bits) <;> simp [domain,guard,failure,ok] at found
      rw [← found,integer_bytes _ _ domain,integer_low,decode_low]

private theorem laneNat (w : UInt64) (small : k < 8) :
    (lane w k).toNat = w.toNat / 2^(8*k) % 2^8 := by
  rw [lane,UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show 8*k < 2^64 by omega),Nat.mod_eq_of_lt (show 8*k < 64 by omega)]

theorem unpack_lane (found : unpack t bits = some v) (inside : k < width t) :
    lane (raw v) k = lane bits k := by
  have small := Nat.lt_of_lt_of_le inside (bounded t)
  have h := congrArg (· % 2^(8*k+8)) (unpack_low found)
  have divides : 2^(8*k+8) ∣ 2^(8*width t) := Nat.pow_dvd_pow _ (by omega)
  simp only [Nat.mod_mod_of_dvd _ divides] at h
  apply UInt8.toNat_inj.mp
  rw [laneNat _ small,laneNat _ small]
  rw [Nat.pow_add] at h
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,h]

end Scalar

end ViveProofs.Objects
