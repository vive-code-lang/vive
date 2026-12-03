-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Model

/-! The high marker of a lane names its own most significant
    bit. Shifts shorter than one octet can bring any of its
    other bits into that marker without crossing lanes. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

def mark (v : UInt8) := v.toBitVec.msb
def flag (x : UInt64) (i : Nat) := mark (lane x i)
def bit (v : UInt8) (b : Nat) := v.toBitVec.getLsbD b
theorem mark_eq (v : UInt8) : mark v = decide (128 ≤ v.toNat) := BitVec.msb_eq_decide ..
theorem mask (v : UInt8) : mark v = bit v 7 := rfl
@[simp] theorem mark_and (u v : UInt8) : mark (u &&& v) = (mark u && mark v) := by simp [mark]
@[simp] theorem mark_or (u v : UInt8) : mark (u ||| v) = (mark u || mark v) := by simp [mark]
@[simp] theorem mark_xor (u v : UInt8) : mark (u ^^^ v) = (mark u ^^ mark v) := by simp [mark]
@[simp] theorem flag_and (x y i) : flag (x &&& y) i = (flag x i && flag y i) := by simp [flag]
@[simp] theorem flag_or (x y i) : flag (x ||| y) i = (flag x i || flag y i) := by simp [flag]
@[simp] theorem flag_xor (x y i) : flag (x ^^^ y) i = (flag x i ^^ flag y i) := by simp [flag]
@[simp] theorem unset (i) : flag 0 i = false := by simp [flag]; rfl
theorem tooHigh (x : UInt64) (h : 8 ≤ i) : flag x i = false := by rw [flag,outside x h]; rfl
theorem highSet (h : i<8) : flag high i = true := by rw [flag,highAt h]; rfl
theorem rightFlag (x : UInt64) (h : k<8) (i) : flag (x >>> (Endian.bits k).toUInt64) i = flag x (i+k) :=
  congrArg mark (right x h i)

private theorem narrow (h : k<64) : (k.toUInt64.toBitVec % 64).toNat = k := by
  rw [BitVec.toNat_umod]
  change k.toUInt64.toNat % 64 = k
  rw [UInt64.toNat_ofNat_of_lt' (show k<2^64 by omega),Nat.mod_eq_of_lt h]

theorem lane_bit (x : UInt64) (h : i<8) (k : b<8) : bit (lane x i) b = x.toBitVec.getLsbD (8*i+b) := by
  rw [asShift x h]
  simp only [bit,UInt64.toBitVec_toUInt8,BitVec.getLsbD_setWidth,k,decide_true,Bool.true_and,
    UInt64.toBitVec_shiftRight,BitVec.ushiftRight_eq',BitVec.getLsbD_ushiftRight,narrow (Endian.count h)]
  rfl

theorem shifted (x : UInt64) (h : i<8) (k : b<8) :
    flag (x <<< b.toUInt64) i = bit (lane x i) (7-b) := by
  rw [flag,mask,lane_bit _ h (by decide),lane_bit _ h (by omega)]
  have small : b < 64 := by omega
  have p : 8*i+7<64 := by omega
  have q : ¬8*i+7<b := by omega
  have eq : 8*i+7-b = 8*i+(7-b) := by omega
  simp only [UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq',BitVec.getLsbD_shiftLeft,narrow small,p,q,eq]
  rfl

/-- A finite proposition on octets can be checked by kernel reduction over
    all possible eight-bit values. -/
theorem byByte {P : UInt8 → Prop} (h : ∀ i : Fin 256, P i.val.toUInt8) (x : UInt8) : P x := by
  have e := h ⟨x.toNat,x.toNat_lt⟩
  simpa using e

end Vive.Core.Reference.Library.Bytes.Lanes
