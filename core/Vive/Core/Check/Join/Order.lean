-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.JoinProof

/-! The order witnessed by a successful production merge. Without
    slot-shape assumptions, forgotten slots need only the source
    permission and parent sets preserve all in-range occurrences. -/
namespace Vive.Core.Check.Join

open Typing

theorem Below.trans (left : Below slot n a b) (right : Below slot n b c) : Below slot n a c := by
  rcases right with rfl | forget | ⟨p,f,rfl,rfl⟩ | ⟨read,loan,plain,sub⟩
  · exact left
  · exact .inr (.inl forget)
  · cases f with
    | none => exact left
    | some j =>
      rcases left with rfl | ⟨_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,plain,_⟩
      · exact .inr (.inr (.inl ⟨_,_,rfl,rfl⟩))
      · contradiction
      · cases e
      have no := unprojected_plain plain
      contradiction
  rcases left with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl,rfl⟩ | ⟨input,_,_,up⟩
  · exact .inr (.inr (.inr ⟨read,loan,plain,sub⟩))
  · contradiction
  · exact .inr (.inr (.inr ⟨rfl,loan,plain,sub⟩))
  exact .inr (.inr (.inr ⟨input,loan,plain,fun k lt h => sub k lt (up k lt h)⟩))

def Covers (slots : Array Slot) (a b : Live) := ∀ i < slots.size, Below slots[i]! slots.size a[i]! b[i]!

theorem Covers.refl : Covers slots a a := fun _ _ => .inl rfl

theorem Covers.trans (x : Covers slots a b) (y : Covers slots b c) : Covers slots a c :=
  fun i h => (x i h).trans (y i h)

theorem covers_merge (w : a.size = slots.size) (hit : joinLive slots a b = .ok result_) :
    (result_.getD a).size = slots.size ∧ Covers slots a (result_.getD a) ∧ Covers slots b (result_.getD a) := by
  obtain ⟨len,_,each⟩ := joinLive_selected w hit
  exact ⟨len.trans w,fun i h => (chosen (each i h)).1,fun i h => (chosen (each i h)).2⟩

theorem Covers.typed (h : Covers slots a b) (valid : MergeableFrame slots a) (w : b.size = slots.size) :
    (frames slots).le a b :=
  (frames_iff valid.1).mpr ⟨w,fun i hi => (h i hi).typed (valid.2 i hi)⟩

end Vive.Core.Check.Join
