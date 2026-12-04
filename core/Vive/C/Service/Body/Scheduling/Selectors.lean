-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Routing

/-!
# Finite representatives for every thread selector

The chooser uses one low bit for each occupied scope on the selected
path. Reducing a tick modulo the task's period preserves the entire
deferred effect, including its behavior at every launch configuration.
-/
namespace Vive.C.Service.Body.Scheduling


def Task.width (task : Task) := 2^task.depth

theorem Task.width_pos (task : Task) : 0 < task.width := Nat.pow_pos (by decide)

theorem same {i j : Nat} (k : Nat) (t : Task) (room : t.depth ≤ k)
    (low : i % 2^k = j % 2^k) : visit defs i start w t = visit defs j start w t := by
  induction k generalizing t i j with
  | zero => cases t <;> simp_all [Task.depth,visit]
  | succ k ih =>
    cases t <;> try rfl
    case joined scope left right =>
      have ok : left.depth ≤ k ∧ right.depth ≤ k := by simp [Task.depth] at room; omega
      rw [Nat.pow_succ'] at low
      have bit : i%2 = j%2 := by
        have := congrArg (· % 2) low
        simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 (2^k))] using this
      have rest : i/2 % (2^k) = j/2 % (2^k) := by
        have := congrArg (· / 2) low
        simpa only [Nat.mod_mul_right_div_self] using this
      have l := ih left ok.1 rest
      have r := ih right ok.2 rest
      simp only [visit,Scope.pickLeft,bit,l,r]

theorem reduced (t : Task) (tick : Nat) : visit defs (tick % t.width) start w t = visit defs tick start w t :=
  same t.depth t (Nat.le_refl _) (Nat.mod_mod tick _)

/-- One representative per leaf. A long chain of nested scopes with
    retired siblings has only linearly many leaves. -/
def Task.selectors : Task → List Nat
  | .joined _ l r => l.selectors.map (2*·) ++ r.selectors.map (2*·+1)
  | _ => [0]

theorem representative (t : Task) (i : Nat) :
    ∃ k ∈ t.selectors, visit defs k started w t = visit defs i started w t := by
  induction t generalizing i with
  | joined s l r left right =>
    cases chosen : s.pickLeft l r i
    · obtain ⟨k,mem,eq⟩ := right (i/2)
      refine ⟨2*k+1,List.mem_append_right _ (List.mem_map.mpr ⟨k,mem,rfl⟩),?_⟩
      have pick : s.pickLeft l r (2*k+1) = false := by
        unfold Scope.pickLeft at *
        cases a : l.stopped <;> cases b : r.stopped <;> cases c : s.parallel <;> simp_all
      simp only [visit,pick,chosen,Bool.false_eq_true,if_false,show (2*k+1)/2 = k by omega,eq]
    · obtain ⟨k,mem,eq⟩ := left (i/2)
      refine ⟨2*k,List.mem_append_left _ (List.mem_map.mpr ⟨k,mem,rfl⟩),?_⟩
      have pick : s.pickLeft l r (2*k) = true := by
        simp [Scope.pickLeft] at chosen ⊢
        exact chosen.1
      simp only [visit,pick,chosen,if_true,show (2*k)/2 = k by omega,eq]
  | queued | done | exit | active | part | blocked => exact ⟨0,by simp [Task.selectors],rfl⟩

end Vive.C.Service.Body.Scheduling
