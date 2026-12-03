-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Word

/-! Reading to an arbitrary byte end from a scalar boundary produces a prefix of the remaining text. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open ViveProofs.Text (Suffix width)

private theorem till (xs : List Char) (i end_ : String.Pos) :
    ∃ tail, xs = String.extract.go₂ xs i end_ ++ tail := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    rw [String.extract.go₂]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨rest,eq⟩ := ih (i+c)
      exact ⟨rest,congrArg (List.cons c) eq⟩

private theorem advance (pre xs : List Char) (i : Nat) (end_ : String.Pos) :
    String.extract.go₁ (pre ++ xs) ⟨i⟩ ⟨i + width pre⟩ end_ = String.extract.go₂ xs ⟨i + width pre⟩ end_ := by
  induction pre generalizing i with
  | nil => cases xs <;> simp [String.extract.go₁,String.extract.go₂]
  | cons c cs ih =>
    have skip : (⟨i⟩ : String.Pos) ≠ ⟨i + width (c :: cs)⟩ := by
      intro e; have pos := c.utf8Size_pos; have := String.Pos.mk.inj e; rw [ViveProofs.Text.width_cons] at this;omega
    rw [List.cons_append,String.extract.go₁,if_neg skip]
    simpa only [ViveProofs.Text.shift_pos,ViveProofs.Text.width_cons,Nat.add_assoc] using ih (i+c.utf8Size)

theorem remainder {s : String} (read : Suffix s i xs) (end_ : String.Pos) :
    ∃ tail, xs = (s.extract ⟨i⟩ end_).toList ++ tail := by
  obtain ⟨front,rfl,rfl⟩ := read
  unfold String.extract
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · have step := advance front xs 0 end_
    simp only [Nat.zero_add] at step
    change ∃ tail, xs = String.extract.go₁ (front ++ xs) ⟨0⟩ ⟨width front⟩ end_ ++ tail
    rw [step]
    exact till xs _ _


end Navigation

end ViveProofs.Diagnostics.Editor
