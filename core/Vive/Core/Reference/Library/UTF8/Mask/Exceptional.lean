-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Leads

/-! The equality masks select the octet following a restricted
    lead. Marker bits five and four distinguish the exceptional
    continuation ranges within 0x80..0xbf. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Bytes.Lanes (flag lane bit)
variable {w : UInt64} {i : Nat}

theorem lower (h : allowed w = two w) (lt : i<8) (s : starts w i) : 194 ≤ val w i := by
  have e := congrArg (fun v => flag v i) h
  change 192 ≤ val w i at s
  simp only [allowed,Bytes.Lanes.flag_and,Bytes.Lanes.atLeast_flag _ _ lt,Bytes.Lanes.repeated _ lt,twoFlag,
    decide_eq_true s,Bool.and_true,decide_eq_true_eq] at e
  exact e

theorem narrow (h : three w=0) (i) : val w i < 224 := by
  have e := congrArg (fun v => flag v i) h
  simp only [threeFlag,Bytes.Lanes.unset,decide_eq_false_iff_not] at e
  omega
theorem upper (h : three w=0 ∨ (exceptional w=0 ∧ bad w=0)) (lt : i<8) : val w i ≤ 244 := by
  rcases h with h | ⟨h,_⟩
  · have := narrow h i; omega
  · have e := congrArg (fun v => flag v i) h
    simp only [exceptional,Bytes.Lanes.atLeast_flag _ _ lt,Bytes.Lanes.repeated _ lt,Bytes.Lanes.unset] at e
    have t : ¬245 ≤ val w i := of_decide_eq_false e
    omega

private theorem afterFlag (h : i+1<8) (b : UInt8) :
    flag (after w b) i = decide (val w (i+1) = b.toNat) := by
  rw [after,back1,Bytes.Lanes.equal_flag _ _ h,Bytes.Lanes.repeated _ h]
  simp only [val,UInt8.toNat_inj]

private def continuationBits (b : UInt8) := continuation b.toNat →
  bit b 5 = decide (160 ≤ b.toNat) ∧ (bit b 4 || bit b 5) = decide (144 ≤ b.toNat)
private instance (b) : Decidable (continuationBits b) := by unfold continuationBits; infer_instance
set_option maxRecDepth 2048 in
private theorem cutoffs (b : UInt8) : continuationBits b := Bytes.Lanes.byByte (P := continuationBits) (by decide) b

private def violates (a b : Nat) :=
  (decide (a=224) && !decide (160≤b)) || (decide (a=237) && decide (160≤b)) ||
  (decide (a=240) && !decide (144≤b)) || (decide (a=244) && decide (144≤b))
private theorem toggle (p q : Bool) : ((p && q) ^^ p) = (p && !q) := by cases p <;> cases q <;> rfl

private theorem mask (lt : i+1 < 8) (b : continuation (val w i)) :
    flag (bad w) i = violates (val w (i+1)) (val w i) := by
  have le : i<8 := by omega
  obtain ⟨one,two⟩ := cutoffs (lane w i) b
  simp only [bad,Bytes.Lanes.flag_and,Bytes.Lanes.flag_or,Bytes.Lanes.flag_xor,afterFlag lt,shifted2 le,
    shifted3 le,toggle]
  rw [two,one]; rfl

private theorem eligible (h : violates a b=false) (within : continuation b) : first a b := by
  simp [violates] at h
  unfold continuation at within
  unfold first low high
  by_cases p : a=224 <;> by_cases q : a=237 <;> by_cases r : a=240 <;> by_cases s : a=244 <;> simp_all <;> omega

theorem second (h : three w=0 ∨ (exceptional w=0 ∧ bad w=0)) (lt : i+1<8) (cont : continuation (val w i)) :
    first (val w (i+1)) (val w i) := by
  apply eligible _ cont
  rcases h with n | ⟨_,ok⟩
  · have l := narrow n (i+1)
    simp [violates]; omega
  · rw [←mask lt cont,ok,Bytes.Lanes.unset]

end Vive.Core.Reference.Library.UTF8.Mask
