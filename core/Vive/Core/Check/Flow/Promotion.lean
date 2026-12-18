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

private theorem parent_bit (ok : ordinary state) (parent : state.parents.any p) (k : Bool) : bit k state := by
  cases state <;> first | contradiction | rfl

private theorem rebase (prior : Rebased s t) (ok : ordinary s[i]!) (parent : s[i]!.parents.any p) :
    Rebased s (t.set! i (WindowOrigins.state roots)) := by
  intro j
  rw [set_cell]
  split
  · rename_i h
    cases h.1
    cases roots <;> exact .inr ⟨rfl,fun k => (parent_bit ok parent k).symm⟩
  exact prior j

private def Current (s : Live) (option : Option {v : Live // v.size = s.size}) :=
  Rebased s (option.getD ⟨s,rfl⟩).val

private theorem current_step (member : ordinary s[i]!) (prior : Current s old) :
    Current s (rebaseWindow types scheduled s ends old i) := by
  unfold rebaseWindow
  split <;> try exact prior
  rename_i active
  have parent : s[i]!.parents.any ends.contains := by
    have active := (WindowOrigins.active_iff.mp active).2.1
    unfold WindowOrigins.parents at active
    cases hit : s[i]? <;> simp [getElem!_def,hit] at active ⊢ <;> assumption
  unfold Current
  dsimp only [Option.getD]
  cases h : WindowOrigins.checkedSources types scheduled s ends i with
  | cons x xs => exact rebase (roots:=x::xs) prior member parent
  | nil =>
    change Rebased s ((old.getD ⟨s,rfl⟩).val.set! i s[i]!)
    intro j
    rw [set_cell]
    split
    · rename_i hit; cases hit.1; exact .inl rfl
    exact prior j

private theorem swept {results : List Nat} (plain : ∀ i ∈ results, ordinary s[i]!) (init : Current s old) :
    Current s (results.foldl (rebaseWindow types scheduled s ends) old) := by
  induction results generalizing old with
  | nil => exact init
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at plain
    exact ih plain.2 (current_step plain.1 init)

private theorem retiring (plain : ∀ i ∈ results, ordinary s[i]!) :
    Current s (retireWindows types results s op) := by
  unfold retireWindows
  split <;> try exact Rebased.refl
  split <;> first | exact Rebased.refl | exact swept plain Rebased.refl

theorem promote_rebases (layout : Layout c) (ok : Placed c.scope input.live) :
    Rebased input.live (promote c ins input).live := by
  unfold promote
  split <;> try exact Rebased.refl
  rename_i op y n
  split <;> try exact Rebased.refl
  rename_i i hit
  have h := retiring (types:=c.slots) (op := op) (fun i h => layout.window ok h)
  rw [hit] at h
  exact h

end Vive.Core.Check.Flow
