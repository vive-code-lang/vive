-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.LowWord.Rules
import Vive.Core.IR.Word.ShiftProof

namespace Vive.Core.LowWord
open IR (Bin WordWidth)

variable {x y u v mask : UInt64} {narrow : Bool} {f : Bin} {width : WordWidth}

def agrees (narrow : Bool) (x y : UInt64) : Prop :=
  if narrow then x.toUInt32 = y.toUInt32 else x = y

theorem agrees_low (same : agrees narrow x y) : x.toUInt32 = y.toUInt32 := by
  cases narrow <;> simp [agrees] at same
  · rw [same]
  · exact same

theorem modular_congr (op : modular f = true) (a : x.toUInt32 = u.toUInt32)
    (b : y.toUInt32 = v.toUInt32) : (f.eval x y).toUInt32 = (f.eval u v).toUInt32 := by
  cases f <;> simp_all [modular,IR.Bin.eval]

theorem mod_congr (h : x.toUInt32 = y.toUInt32) {n : Nat} (dvd : n ∣ 2^32) :
    x.toNat % n = y.toNat % n := by
  have eq := congrArg UInt32.toNat h
  simp only [UInt64.toNat_toUInt32] at eq
  simpa only [Nat.mod_mod_of_dvd _ dvd] using congrArg (· % n) eq

theorem shift_congr (small : signedLow (.ashr width) = true)
    (a : x.toUInt32 = u.toUInt32) (b : y.toUInt32 = v.toUInt32) :
    width.signedShift x y = width.signedShift u v := by
  have divisors : 2^width.bits ∣ 2^32 ∧ width.bits ∣ 2^32 := by
    cases width <;> simp [signedLow,IR.WordWidth.bits] at * <;> decide
  have same : x.toBitVec.setWidth width.bits = u.toBitVec.setWidth width.bits := by
    apply BitVec.eq_of_toNat_eq
    simpa using mod_congr a divisors.1
  apply UInt64.toBitVec_inj.mp
  simp only [WordWidth.signedShift_bits,same,mod_congr b divisors.2]

theorem mask_congr (h : x.toUInt32 = y.toUInt32) (small : mask.toNat < 2^32) :
    x &&& mask = y &&& mask := by
  calc
    x &&& mask = (x &&& mask).toUInt32.toUInt64 := by
      apply UInt64.toNat_inj.mp
      have bound : (x &&& mask).toNat < 2^32 := by
        rw [UInt64.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right small
      simp only [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt bound]
    _ = (y &&& mask).toUInt32.toUInt64 := by simp [h]
    _ = y &&& mask := by
      apply UInt64.toNat_inj.mp
      have bound : (y &&& mask).toNat < 2^32 := by
        rw [UInt64.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right small
      simp only [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt bound]

end Vive.Core.LowWord
