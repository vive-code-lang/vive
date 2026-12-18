-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Layout

/-! Descriptor retirement changes outstanding parents in a
    descriptor. Both occupancy predicates describe the descriptor's
    presence throughout that change. -/

namespace Vive.Core.Check.Flow

def Rebased (s t : Live) : Prop :=
  ∀ i : Nat, t[i]! = s[i]! ∨ (ordinary t[i]! ∧ ∀ k, bit k t[i]! = bit k s[i]!)

theorem Rebased.refl : Rebased s s := fun _ => .inl rfl

theorem Rebased.placed (step : Rebased s t) (ok : Placed c s) : Placed c t := by
  intro i
  rcases step i with eq | h
  · rw [eq]; exact ok i
  exact .inl h.1

theorem Rebased.agrees (step : Rebased s t) (ok : Agrees k bits s) : Agrees k bits t := by
  intro i
  rcases step i with eq | h
  · rw [eq]; exact ok i
  rw [h.2]; exact ok i

private theorem read_bit (on : SlotState.isRead v) (k : Bool) : bit k v := by
  cases v <;> first | rfl | contradiction

private def Current (s : Live) (edit : WindowEdit s) :=
  Rebased s (edit.getD ⟨s,rfl⟩).val

private theorem current_step (prior : Current s old) :
    Current s (rebaseWindow types scheduled s ends old i) := by
  unfold rebaseWindow
  split <;> try exact prior
  rename_i active
  change Rebased s ((old.getD ⟨s,rfl⟩).val.set! i _)
  intro j
  rw [set_cell]
  by_cases hit : i = j ∧ i < (old.getD ⟨s,rfl⟩).val.size
  · rw [if_pos hit]
    cases hit.1
    cases WindowOrigins.checkedSources types scheduled s ends i with
    | nil => exact .inl rfl
    | cons x xs =>
      refine .inr ⟨rfl,fun k => ?_⟩
      rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
      exact (read_bit (WindowOrigins.active_iff.mp active).1 k).symm
  rw [if_neg hit]
  exact prior j

private theorem swept (xs : List Nat) (init : Current s old) :
    Current s (xs.foldl (rebaseWindow types scheduled s ends) old) := by
  induction xs generalizing old with
  | nil => exact init
  | cons x xs ih => exact ih (current_step init)

private theorem retiring (types : Array Slot) (results : List Nat) (s : Live) (op : Op) :
    Current s (retireWindows types results s op) := by
  unfold retireWindows
  split <;> try exact Rebased.refl
  dsimp only
  split <;> first | exact Rebased.refl | exact swept _ Rebased.refl

theorem promote_no_end (h : Typing.endingSlots op = []) : promote c (.step op y n) row = row := by
  simp [promote,retireWindows,h]

theorem promote_rebases (c : Config) (ins : Instr) (input : Payload) :
    Rebased input.live (promote c ins input).live := by
  unfold promote
  split <;> try exact Rebased.refl
  rename_i op y n
  split <;> try exact Rebased.refl
  rename_i i hit
  have h := retiring c.slots c.returnedWindows input.live op
  rw [hit] at h
  exact h

end Vive.Core.Check.Flow
