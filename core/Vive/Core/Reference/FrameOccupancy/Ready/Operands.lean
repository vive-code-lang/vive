-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Facts

/-! A reached frame realizes its flow facts. A definite operand fact
    establishes that reading the physical slot succeeds. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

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

theorem Matches.textView (seen : Matches rs args a s) (typed : a[i]!.fits .text) :
    ∃ v, readByteView s i = .ok v := by
  obtain ⟨_,held,shape⟩ := seen.operand typed
  cases shape with
  | @text v _ => exact ⟨v,by simp [readByteView,held,bind,Except.bind,pure,Except.pure]⟩

theorem traverseList (xs : List α) (s : β) {f : α → β → Result (ForInStep β)}
    (take : ∀ x ∈ xs, ∀ s, ∃ y, f x s = .ok y) :
    ∃ t, forIn xs s f = .ok t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl⟩
  | cons a rest ih =>
    obtain ⟨b,one⟩ := take a List.mem_cons_self s
    rw [List.forIn_cons,one]
    cases b with
    | done x => exact ⟨x,rfl⟩
    | yield x => exact ih x (fun y hy => take y (.tail _ hy))

end Vive.Core.Reference.FrameOccupancy.Composition
