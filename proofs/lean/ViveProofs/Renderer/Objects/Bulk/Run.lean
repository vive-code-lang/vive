-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Forward

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

private theorem persists (done : Bulk.cold c base k f = .returned ok s m) (n) :
    Bulk.cold c base (k+n) f = .returned ok s m := by
  induction k generalizing f with
  | zero => cases done
  | succ k ih =>
    rw [Nat.succ_add,Bulk.cold,iterate]
    rw [Bulk.cold,iterate] at done
    cases e : coldStep c base f <;> simp only [e] at done ⊢
    · exact ih done
    · exact done
    all_goals cases done

/-- A checked return is realized after any shortcut to a reached state. -/
theorem reflect (aligned : Aligned p x y) (safe : Safe p base y)
    (done : Bulk.cold c base n y = .returned flag t bytes) :
    ∃ k, Bulk.execute h base k x = .returned flag t bytes := by
  induction n generalizing x y with
  | zero => cases done
  | succ n ih =>
    have plain : ∃ k, Bulk.execute h base k y = .returned flag t bytes := by
      rcases ordinaryStep p safe with ⟨_,_,a,b,pair,ok⟩ | ⟨_,_,_,a,b⟩
      · simp only [Bulk.cold,iterate,b] at done
        obtain ⟨k,hot⟩ := ih pair ok done
        exact ⟨k+1,by simpa only [Bulk.execute,iterate,a] using hot⟩
      · simp only [Bulk.cold,iterate,b] at done
        cases done
        exact ⟨1,by simp [Bulk.execute,iterate,a]⟩
    cases aligned with
    | same => exact plain
    | entry =>
      obtain ⟨f,step_,k,path⟩ := enter p safe
      have resume : ∃ i, Bulk.execute h base i f = .returned flag t bytes := by
        cases k with
        | zero => cases path; exact plain
        | succ k =>
          have ends := persists done k
          rw [show n+1+k = k+1+n by omega,follow path] at ends
          exact ih .same (safe.after path) ends
      obtain ⟨i,hot⟩ := resume
      exact ⟨i+1,by simpa only [Bulk.execute,iterate,step_] using hot⟩

theorem backward (safe : Safe p base (initial c s m)) (fuel : Nat) :
    ∃ k, Together (fun _ _ => True) (Bulk.execute h base k (initial h s m))
      (Bulk.cold c base fuel (initial c s m)) := by
  rw [initial_eq p]
  cases done : Bulk.cold c base fuel (initial c s m) with
  | undefined => exact (safe.1 fuel done).elim
  | fault => exact (noFault p done).elim
  | running f => exact ⟨0,.pending trivial⟩
  | returned =>
    obtain ⟨k,hot⟩ := reflect p .same safe done
    exact ⟨k,by rw [hot]; exact .returned⟩

end ViveProofs.Renderer.Objects.Bulk
