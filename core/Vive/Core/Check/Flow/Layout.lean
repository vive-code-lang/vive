-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Transfer
import Vive.Core.Check.Flow

/-! Only nominal slots of a frame with place projections can hold a partition. -/

namespace Vive.Core.Check.Flow

def Layout (c : Config) := ∀ i, Partitionable c.scope i → c.places.isSome

private theorem has_place (slots : Array Slot) (part : partition (slots[·]!) root fields) :
    slots.any (·.placeHome.isSome) := by
  cases fields with
  | nil => contradiction
  | cons i ids =>
    have home := (Bool.and_eq_true_iff.mp part).2
    have slot := List.all_eq_true.mp home (i,0) (by simp)
    have key : slots[i]!.placeHome = some (root,0) := eq_of_beq slot
    have inside : i < slots.size := by
      by_cases h : i < slots.size
      · exact h
      rw [getElem!_def,getElem?_neg slots i h] at key
      contradiction
    rw [getElem!_pos slots i inside] at key
    apply Array.any_eq_true.mpr
    exact ⟨i,inside,by simp [key]⟩

theorem setup_layout (d : Proc) : Layout (setup p d code d.slots.toArray quiet plan detail) := by
  intro i possible
  obtain ⟨_,fields,part⟩ := possible
  change (Places.ofSlots d.slots.toArray).isSome
  rw [Places.ofSlots_isSome]
  exact has_place _ part

theorem plain_bit (h : ordinary v) : bit true v = bit false v := by
  cases v <;> first | rfl | contradiction

theorem Placed.cleanup (cfg : Layout c) (places : c.places.isSome = false) (ok : Placed c.scope s)
    (bits : Agrees false occ s) : Agrees true occ s := by
  intro i
  rcases ok i with ordinary | possible
  · rw [plain_bit ordinary]; exact bits i
  have conflict := cfg i possible
  rw [places] at conflict
  contradiction

end Vive.Core.Check.Flow
