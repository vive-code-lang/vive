-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitCount

/-! The lowest set bit of a word and its removal. -/
namespace Vive.BitEnd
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

theorem low_count_eq (x : UInt64) (i : Nat) (h : i<64)
    (hit : x.toBitVec.getLsbD i = true) (low : ∀ j<i, x.toBitVec.getLsbD j = false) :
    (Vive.BitEnd.low.count x).toNat = i := by
  have nz : (x==0) = false := beq_eq_false_iff_ne.mpr (by rintro rfl; simp at hit)
  have lt : 2^i < 2^64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i≤63 by omega)) (by decide)
  rw [Vive.BitEnd.count,nz]
  change (x &&& (0-x)).toNat.log2.toUInt64.toNat = _
  rw [isolated x i h hit low,UInt64.toNat_ofNat_of_lt' lt,Nat.log2_two_pow,UInt64.toNat_ofNat_of_lt' (show i<2^64 by omega)]

theorem clear_lowest_bit (x : UInt64) (i : Nat) (h : i<64) :
    (x &&& (x-1)).toBitVec.getLsbD i = true ↔
    x.toBitVec.getLsbD i = true ∧ ∃ j<i, x.toBitVec.getLsbD j = true := by
  change (x.toBitVec &&& (x.toBitVec - 1#64)).getLsbD i = true ↔ _
  rw [←BitVec.not_neg,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_neg]
  by_cases a : ∃ j<i, x.toBitVec.getLsbD j = true <;> simp [a,h]
end Vive.BitEnd
