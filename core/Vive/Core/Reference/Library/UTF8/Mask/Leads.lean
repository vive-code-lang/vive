-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Code

/-! Read the provider’s marker bits back as octet ranges.
    The shifted demand mask names exactly the positions
    following a sufficiently wide leading byte. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Bytes.Lanes (lane mark bit flag)
variable {w : UInt64} {i : Nat}
theorem shifted1 (lt : i<8) : flag (w <<< 1) i = bit (lane w i) 6 := Bytes.Lanes.shifted _ lt (b := 1) (by decide)
theorem shifted2 (lt : i<8) : flag (w <<< 2) i = bit (lane w i) 5 := Bytes.Lanes.shifted _ lt (b := 2) (by decide)
theorem shifted3 (lt : i<8) : flag (w <<< 3) i = bit (lane w i) 4 := Bytes.Lanes.shifted _ lt (b := 3) (by decide)
theorem back1 (w : UInt64) (i : Nat) : flag (w >>> 8) i = flag w (i+1) := Bytes.Lanes.rightFlag _ (k := 1) (by decide) _
theorem back2 (w : UInt64) (i : Nat) : flag (w >>> 16) i = flag w (i+2) := Bytes.Lanes.rightFlag _ (k := 2) (by decide) _
theorem back3 (w : UInt64) (i : Nat) : flag (w >>> 24) i = flag w (i+3) := Bytes.Lanes.rightFlag _ (k := 3) (by decide) _
theorem top (w i) : flag (highs w) i = decide (128 ≤ val w i) := by
  by_cases lt : i<8
  · simp [highs,Bytes.Lanes.highSet lt]; exact Bytes.Lanes.mark_eq _
  · rw [Bytes.Lanes.tooHigh _ (Nat.le_of_not_gt lt),val,Bytes.Lanes.outside _ (Nat.le_of_not_gt lt)]; rfl

private def flags (b : UInt8) :=
  (decide (128≤b.toNat) && bit b 6) = decide (192≤b.toNat) ∧
  (decide (192≤b.toNat) && bit b 5) = decide (224≤b.toNat) ∧
  (decide (224≤b.toNat) && bit b 4) = decide (240≤b.toNat)
private instance (b) : Decidable (flags b) := by unfold flags; infer_instance
set_option maxRecDepth 2048 in
private theorem each (b) : flags b := Bytes.Lanes.byByte (P := flags) (by decide +kernel) b

theorem twoFlag (w i) : flag (two w) i = decide (192 ≤ val w i) := by
  by_cases lt : i<8
  · rw [two,Bytes.Lanes.flag_and,top,shifted1 lt]; exact (each _).1
  · rw [Bytes.Lanes.tooHigh _ (Nat.le_of_not_gt lt),val,Bytes.Lanes.outside _ (Nat.le_of_not_gt lt)]; rfl
theorem threeFlag (w i) : flag (three w) i = decide (224 ≤ val w i) := by
  by_cases lt : i<8
  · rw [three,Bytes.Lanes.flag_and,twoFlag,shifted2 lt]; exact (each _).2.1
  · rw [Bytes.Lanes.tooHigh _ (Nat.le_of_not_gt lt),val,Bytes.Lanes.outside _ (Nat.le_of_not_gt lt)]; rfl
theorem fourFlag (w i) : flag (four w) i = decide (240 ≤ val w i) := by
  by_cases lt : i<8
  · rw [four,Bytes.Lanes.flag_and,threeFlag,shifted3 lt]; exact (each _).2.2
  · rw [Bytes.Lanes.tooHigh _ (Nat.le_of_not_gt lt),val,Bytes.Lanes.outside _ (Nat.le_of_not_gt lt)]; rfl

theorem required (w i) : flag (need w) i ↔ demand w i := by
  simp [need,back1,back2,back3,twoFlag,threeFlag,fourFlag,demand,or_assoc]
theorem continuation_ (w i) : flag (actual w) i ↔ continuation (val w i) := by
  rw [actual,Bytes.Lanes.flag_xor,top,twoFlag]
  by_cases a : 128 ≤ val w i <;> by_cases b : 192 ≤ val w i <;> simp [a,b,continuation] <;> omega

private theorem tailBits (h : i<8) :
    flag 128 i = decide (i<1) ∧ flag 0x8080 i = decide (i<2) ∧ flag 0x808080 i = decide (i<3) := by
  exact (show ∀ j : Fin 8, flag 128 j = decide (j.val<1) ∧ flag 0x8080 j = decide (j.val<2) ∧
    flag 0x808080 j = decide (j.val<3) by decide +kernel) ⟨i,h⟩

theorem room (h : overhang w = 0) (hi : i<8) (s : starts w i) : span w i ≤ i+1 := by
  obtain ⟨a,b,c⟩ := tailBits hi
  have t := congrArg (fun x => flag x i) h
  simp [overhang,twoFlag,threeFlag,fourFlag,a,b,c] at t
  unfold starts at s
  unfold span width
  split <;> first | omega | split <;> first | omega | split <;> omega

end Vive.Core.Reference.Library.UTF8.Mask
