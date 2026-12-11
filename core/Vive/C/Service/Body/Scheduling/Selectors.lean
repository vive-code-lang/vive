-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Peers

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

/-- Only the low bit chooses a side. A retired sibling or a serial
    fallback can make both values select the same side. -/
def Task.selectors : Task → List Nat
  | .joined s l r =>
    (if s.pickLeft l r 0 then l.selectors.map (2*·) else []) ++
    (if s.pickLeft l r 1 then [] else r.selectors.map (2*·+1))
  | _ => [0]

theorem representative_path (t : Task) (i : Nat) :
    ∃ k ∈ t.selectors, visit defs k started w t = visit defs i started w t ∧ t.peers k = t.peers i ∧ t.route k = t.route i := by
  induction t generalizing i with
  | joined s l r left right =>
    cases chosen : s.pickLeft l r i
    · obtain ⟨k,mem,eq,kept,path⟩ := right (i/2)
      have pick (j) : s.pickLeft l r (2*j+1) = false := by
        unfold Scope.pickLeft at *
        cases a : l.stopped <;> cases b : r.stopped <;> cases c : s.parallel <;> simp_all
      refine ⟨2*k+1,?_,?_⟩
      · simp only [Task.selectors,show s.pickLeft l r 1 = false from pick 0,Bool.false_eq_true,if_false]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨k,mem,rfl⟩)
      · simp only [visit,Task.peers,Task.route,pick,chosen,Bool.false_eq_true,if_false,
          show (2*k+1)/2 = k by omega,eq,kept,path,and_self]
    · obtain ⟨k,mem,eq,kept,path⟩ := left (i/2)
      have pick (j) : s.pickLeft l r (2*j) = true := by
        simp [Scope.pickLeft] at chosen ⊢
        exact chosen.1
      refine ⟨2*k,?_,?_⟩
      · simp only [Task.selectors,show s.pickLeft l r 0 = true from pick 0,if_true]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k,mem,rfl⟩)
      · simp only [visit,Task.peers,Task.route,pick,chosen,if_true,show (2*k)/2 = k by omega,eq,kept,path,and_self]
  | queued | done | exit | active | part | blocked => exact ⟨0,by simp [Task.selectors],rfl,rfl,rfl⟩

theorem representative_with_peers (t : Task) (i : Nat) :
    ∃ k ∈ t.selectors, visit defs k started w t = visit defs i started w t ∧ t.peers k = t.peers i := by
  obtain ⟨k,mem,eq,kept,_⟩ := representative_path (defs := defs) (started := started) (w := w) t i
  exact ⟨k,mem,eq,kept⟩

theorem representative (t : Task) (i : Nat) :
    ∃ k ∈ t.selectors, visit defs k started w t = visit defs i started w t := by
  obtain ⟨k,mem,eq,_⟩ := representative_with_peers (defs := defs) (started := started) (w := w) t i
  exact ⟨k,mem,eq⟩

end Vive.C.Service.Body.Scheduling
