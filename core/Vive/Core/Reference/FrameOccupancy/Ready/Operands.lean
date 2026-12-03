-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Facts

/-! A reached frame realizes its flow facts. A definite operand fact
    establishes that reading the physical slot succeeds. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

theorem Matches.operand (seen : Matches rs args a s) (typed : a[i]!.fits k) :
    ∃ v, liveAt s i = .ok v ∧ Shaped rs k v := by
  obtain ⟨v,held,shape⟩ := Fact.shaped (seen.slot i) typed
  exact ⟨v,by simp only [liveAt,← CallInventory.value_eq_join,held],shape⟩

theorem Matches.live (seen : Matches rs args a s) (present : a[i]!.present = some true) :
    ∃ v, liveAt s i = .ok v := by
  obtain ⟨v,read,_⟩ := seen.operand (k := .value) (.inl ⟨rfl,present⟩)
  exact ⟨v,read⟩

def WordOperand (a : Facts) : Arg → Prop
  | .lit _ => True
  | .reg i => a[i]!.fits .word

instance (a x) : Decidable (WordOperand a x) := by cases x <;> unfold WordOperand <;> infer_instance

theorem Matches.word (seen : Matches rs args a s) (typed : WordOperand a x) :
    ∃ n, readArg s x = .ok n := by
  cases x with
  | lit n => exact ⟨n,rfl⟩
  | reg i =>
    obtain ⟨_,held,shape⟩ := seen.operand typed
    cases shape with
    | @word n => exact ⟨n,by simp [readArg,held,bind,Except.bind,pure,Except.pure]⟩

theorem Matches.byteView (seen : Matches rs args a s) (typed : a[i]!.fits .bytes) :
    ∃ v, readByteView s i = .ok v := by
  obtain ⟨_,held,shape⟩ := seen.operand typed
  cases shape with
  | @bytes v => exact ⟨v,by simp [readByteView,held,bind,Except.bind,pure,Except.pure]⟩

end Vive.Core.Reference.FrameOccupancy.Composition
