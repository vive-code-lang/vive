-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Layout

/-! Returned-window promotion changes outstanding parents in a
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
    Rebased s (t.set! i (.fromOrigins root more)) := by
  intro j
  rw [set_cell]
  split
  · rename_i h
    cases h.1
    exact .inr ⟨rfl,fun k => (parent_bit ok parent k).symm⟩
  exact prior j

private theorem maintained {xs : List α} {f : α → β → Id (ForInStep β)} {P : β → Prop} (init : P z)
    (step : ∀ x ∈ xs, ∀ a, P a → ∃ w, f x a = .yield w ∧ P w) : P (forIn xs z f).run := by
  induction xs generalizing z with
  | nil => exact init
  | cons i xs ih =>
    obtain ⟨w,eq,ok⟩ := step _ List.mem_cons_self _ init
    rw [List.forIn_cons,eq]
    exact ih ok (fun x h => step x (List.mem_cons_of_mem _ h))

private def Current (s : Live) (option : Option {v : Live // v.size = s.size}) :=
  Rebased s (option.getD ⟨s,rfl⟩).val

private theorem retiring (plain : ∀ i ∈ results, ordinary s[i]!) :
    Current s (retireWindows results s op) := by
  have nil : Current s none := Rebased.refl
  unfold retireWindows
  by_cases empty : results.isEmpty
  · simp only [if_pos empty]; exact nil
  simp only [if_neg empty,pure_bind,bind_pure]
  split <;> try exact nil
  all_goals
    apply maintained nil
    intro i member old prior
    dsimp only
    split <;> try exact ⟨_,rfl,prior⟩
    rename_i parent
    split <;> try exact ⟨_,rfl,prior⟩
    exact ⟨_,rfl,rebase prior (plain i member) parent⟩

theorem promote_rebases (layout : Layout c) (ok : Placed c.scope input.live) :
    Rebased input.live (promote c ins input).live := by
  unfold promote
  split <;> try exact Rebased.refl
  rename_i op y n
  split <;> try exact Rebased.refl
  rename_i i hit
  have h := retiring (op := op) (fun i h => layout.window ok h)
  rw [hit] at h
  exact h

end Vive.Core.Check.Flow
