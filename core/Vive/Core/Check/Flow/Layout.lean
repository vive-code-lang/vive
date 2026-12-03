-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Transfer
import Vive.Core.Check.Flow

/-! Only nominal slots of a frame with place projections can hold a
    partition. A returned byte window never names a partitioned slot. -/

namespace Vive.Core.Check.Flow

structure Layout (c : Config) : Prop where
  windows : ∀ i ∈ c.returnedWindows, (c.scope.slot i).ty.isWindow
  places : ∀ i, Partitionable c.scope i → c.places.isSome

theorem places_present (slots : Array Slot) :
    (Places.ofSlots slots).isSome = slots.any (·.placeHome.isSome) := by
  unfold Places.ofSlots
  cases eq : slots.any (·.placeHome.isSome) <;> simp only [eq,Bool.false_eq_true,if_false,if_true,pure_bind] <;> rfl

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
  constructor
  · intro i returned
    obtain ⟨⟨slot,k⟩,here,chosen⟩ := List.mem_filterMap.mp returned
    dsimp only at chosen
    split at chosen <;> try contradiction
    rename_i yes
    have eq := Option.some.inj chosen
    subst i
    have arg : d.args[k]? = some slot := List.mem_zipIdx_iff_getElem?.mp here
    have range := (List.getElem?_eq_some_iff.mp arg).1
    have window := (Bool.and_eq_true_iff.mp yes).1
    change d.slots.toArray[k]!.ty.isWindow
    simpa [getElem!_def,Proc.slots,List.getElem?_append_left range,arg] using window
  intro i possible
  obtain ⟨_,fields,part⟩ := possible
  change (Places.ofSlots d.slots.toArray).isSome
  rw [places_present]
  exact has_place _ part

theorem Layout.window (cfg : Layout c) (placed : Placed c.scope s) (h : i ∈ c.returnedWindows) : ordinary s[i]! := by
  rcases placed i with ok | ⟨⟨name,args,ty⟩,_⟩
  · exact ok
  have window := cfg.windows i h
  rw [ty] at window
  contradiction

theorem plain_bit (h : ordinary v) : bit true v = bit false v := by
  cases v <;> first | rfl | contradiction

theorem Placed.cleanup (cfg : Layout c) (places : c.places.isSome = false) (ok : Placed c.scope s)
    (bits : Agrees false occ s) : Agrees true occ s := by
  intro i
  rcases ok i with ordinary | possible
  · rw [plain_bit ordinary]; exact bits i
  have conflict := cfg.places i possible
  rw [places] at conflict
  contradiction

end Vive.Core.Check.Flow
