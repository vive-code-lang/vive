-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Layout
import Vive.Core.Loans.RebasePaths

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

private theorem retiring (types : Array Slot) (results : List Nat) (s : Live) (op : Op) :
    Rebased s (WindowOrigins.image (retireWindows types results s op)) := by
  intro i
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,retireWindows,rebaseWindow,WindowOrigins.sweep_at]
  split <;> try exact .inl rfl
  rename_i active
  cases WindowOrigins.checkedSources types (Typing.scheduled op) s (Typing.endingSlots op) i
  · exact .inl rfl
  refine .inr ⟨rfl,fun k => ?_⟩
  have read := (WindowOrigins.active_iff.mp active.2).1
  change true = bit k (s[i]?.getD .vacant)
  cases st : s[i]?.getD .vacant <;> rw [st] at read <;> first | rfl | contradiction

theorem promote_no_end (h : Typing.endingSlots op = []) : promote c (.step op y n) row = row := by
  simp [promote,retireWindows,WindowOrigins.sweep,h]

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
