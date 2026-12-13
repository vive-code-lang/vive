-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Lanes.Bits
import Vive.BitCount.Low

/-! The least significant set bit lies in the first nonzero byte
    of a word, starting at the low end. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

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
  rw [Vive.BitEnd.low_count_eq _ _ (by omega) yes low]; omega

end Vive.Core.Reference.Library.Bytes.Lanes
