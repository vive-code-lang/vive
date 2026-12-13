-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Bits
import Vive.BitCount

/-! In a little-endian word the first marked byte contains the
    least significant set bit of the high-bit mask. -/
namespace Vive.Core.Reference.Library.UTF8.ASCII
open Bytes.Lanes

private theorem isolated (x : UInt64) (i : Nat) (h : i<64)
    (hit : x.toBitVec.getLsbD i = true) (low : ∀ j<i, x.toBitVec.getLsbD j = false) :
    x &&& (0-x) = (2^i : Nat).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& (0#64-x.toBitVec) = BitVec.ofNat 64 (2^i)
  rw [BitVec.zero_sub]
  apply BitVec.eq_of_getLsbD_eq
  intro j valid
  rw [BitVec.getLsbD_and,BitVec.getLsbD_neg]
  have bit_ : (BitVec.ofNat 64 (2^i)).getLsbD j = decide (j=i) := by
    rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
    simp [valid,eq_comm]
  rw [bit_]
  by_cases lt : j<i
  · simp [low j lt,show j≠i by omega]
  by_cases same : j=i
  · subst j
    have blank : ¬ ∃ j<i, x.toBitVec.getLsbD j = true := by
      rintro ⟨j,lt,set⟩
      rw [low j lt] at set; contradiction
    simp [hit,blank,h]
  have earlier : ∃ k<j, x.toBitVec.getLsbD k = true := ⟨i,by omega,hit⟩
  simp [earlier,valid,same]

private theorem first (x : UInt64) (i : Nat) (h : i<64)
    (hit : x.toBitVec.getLsbD i = true) (low : ∀ j<i, x.toBitVec.getLsbD j = false) :
    (Vive.BitEnd.low.count x).toNat = i := by
  have nz : (x==0) = false := beq_eq_false_iff_ne.mpr (by rintro rfl; simp at hit)
  have lt : 2^i < 2^64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i≤63 by omega)) (by decide)
  rw [Vive.BitEnd.count,nz]
  change (x &&& (0-x)).toNat.log2.toUInt64.toNat = _
  rw [isolated x i h hit low,UInt64.toNat_ofNat_of_lt' lt,Nat.log2_two_pow,UInt64.toNat_ofNat_of_lt' (show i<2^64 by omega)]

private theorem marker (x : UInt64) (k : i<8) (lo : b<8) :
    (x &&& high).toBitVec.getLsbD (8*i+b) = (decide (b=7) && flag x i) := by
  rw [←lane_bit _ k lo,band,highAt k]
  have top : ∀ j : Fin 8, bit 128 j.val = decide (j.val=7) := by decide +kernel
  have at_ := top ⟨b,lo⟩
  change bit 128 b = decide (b=7) at at_
  change ((lane x i &&& 128).toBitVec.getLsbD b) = _
  rw [UInt8.toBitVec_and,BitVec.getLsbD_and]
  change (bit (lane x i) b && bit 128 b) = _
  rw [at_]
  by_cases h : b=7 <;> simp [h,flag,mask]

theorem clear (x : UInt64) : x &&& high = 0 ↔ ∀ i<8, flag x i=false := by
  constructor
  · intro h i lt
    have e := congrArg (fun t => flag t i) h
    simpa [highSet lt] using e
  · intro ok
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro j small
    have lt : j/8<8 := by omega
    have e := marker x lt (show j%8<8 by omega)
    rw [show 8*(j/8)+j%8=j by omega,ok _ lt] at e
    simpa using e

theorem firstByte (x : UInt64) (k : i<8) (hit : flag x i=true)
    (earlier : ∀ j<i, flag x j=false) :
    (Vive.BitEnd.low.count (x &&& high)).toNat/8=i := by
  have start : (x &&& high).toBitVec.getLsbD (8*i+7)=true := by
    rw [marker _ k (by decide),hit]; rfl
  have low : ∀ j<8*i+7, (x &&& high).toBitVec.getLsbD j=false := by
    intro j lt
    have e := marker x (show j/8<8 by omega) (show j%8<8 by omega)
    rw [show 8*(j/8)+j%8=j by omega] at e
    rw [e]
    by_cases h : j%8=7
    · rw [earlier _ (by omega)]; simp
    · simp [h]
  rw [first _ _ (by omega) start low]; omega

end Vive.Core.Reference.Library.UTF8.ASCII
