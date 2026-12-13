-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Bits
import Vive.BitCount

/-! The least significant set bit lies in the first nonzero byte
    of a word, starting at the low end. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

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

private theorem firstLowBit (x : UInt64) (i : Nat) (h : i<64)
    (hit : x.toBitVec.getLsbD i = true) (low : ∀ j<i, x.toBitVec.getLsbD j = false) :
    (Vive.BitEnd.low.count x).toNat = i := by
  have nz : (x==0) = false := beq_eq_false_iff_ne.mpr (by rintro rfl; simp at hit)
  have lt : 2^i < 2^64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show i≤63 by omega)) (by decide)
  rw [Vive.BitEnd.count,nz]
  change (x &&& (0-x)).toNat.log2.toUInt64.toNat = _
  rw [isolated x i h hit low,UInt64.toNat_ofNat_of_lt' lt,Nat.log2_two_pow,UInt64.toNat_ofNat_of_lt' (show i<2^64 by omega)]

private theorem earliest (f : Nat → Bool) (h : ∃ i<n, f i=true) :
    ∃ i<n, f i=true ∧ ∀ j<i, f j=false := by
  induction n with
  | zero => obtain ⟨_,bad,_⟩ := h; omega
  | succ n ih =>
    by_cases before : ∃ i<n,f i=true
    · obtain ⟨i,lt,yes,no⟩ := ih before
      exact ⟨i,by omega,yes,no⟩
    · obtain ⟨i,lt,yes⟩ := h
      refine ⟨i,lt,yes,fun j le => ?_⟩
      cases e : f j
      · rfl
      · exact (before ⟨j,by omega,e⟩).elim

theorem firstNonzero (x : UInt64) (lt : i<8) (hit : lane x i ≠ 0)
    (earlier : ∀ j<i, lane x j=0) :
    (Vive.BitEnd.low.count x).toNat/8=i := by
  have found : ∃ b<8, bit (lane x i) b=true := by
    by_cases h : ∃ b<8, bit (lane x i) b=true
    · exact h
    apply False.elim; apply hit
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro b tiny
    change bit (lane x i) b = _
    cases e : bit (lane x i) b
    · simp
    · exact (h ⟨b,tiny,e⟩).elim
  obtain ⟨b,one,yes,no⟩ := earliest _ found
  rw [lane_bit x lt one] at yes
  have low : ∀ j<8*i+b, x.toBitVec.getLsbD j=false := by
    intro j in_
    have e := lane_bit x (show j/8<8 by omega) (show j%8<8 by omega)
    rw [show 8*(j/8)+j%8=j by omega] at e
    rw [←e]
    by_cases prior : j/8<i
    · rw [earlier _ prior]; simp [bit]
    · rw [show j/8=i by omega]; exact no _ (by omega)
  rw [firstLowBit _ _ (by omega) yes low]; omega

end Vive.Core.Reference.Library.Bytes.Lanes
