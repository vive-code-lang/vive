-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Forward

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c) (fold : Bool)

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

/-- A cold return forces a hot return. A declined gate adds just one
    step before the common branch. An accepted gate reaches a finite
    return path whose cold counterpart must give the observed result. -/
theorem reflect (aligned : Aligned p x y) (safe : Safe p base temps y)
    (done : Bulk.cold c base n y = .returned flag t bytes) :
    ∃ k s, Bulk.execute h fold base k x = .returned flag s bytes ∧ Outside temps s t := by
  induction n generalizing x y with
  | zero => cases done
  | succ n ih =>
    have plain : ∃ k s, Bulk.execute h fold base k y = .returned flag s bytes ∧ Outside temps s t := by
      rcases ordinaryStep p fold safe with ⟨_,_,a,b,pair,ok⟩ | ⟨_,_,_,a,b⟩
      · simp only [Bulk.cold,iterate,b] at done
        obtain ⟨k,s,hot,agree⟩ := ih pair ok done
        exact ⟨k+1,s,by simpa only [Bulk.execute,iterate,a] using hot,agree⟩
      · simp only [Bulk.cold,iterate,b] at done
        cases done
        exact ⟨1,t,by simp [Bulk.execute,iterate,a],fun _ _ => rfl⟩
    cases aligned with
    | same => exact plain
    | entry =>
      rcases enter p fold safe with fallback | ⟨s,u,m,step_,⟨k,path⟩,agree⟩
      · obtain ⟨k,s,hot,eq⟩ := plain
        exact ⟨k+1,s,by simpa only [Bulk.execute,iterate,fallback] using hot,eq⟩
      · obtain ⟨more,ret⟩ := walk (base := base) (s := u) (m := m) p.coldDone rfl
        have all := (follow path more).trans ret
        have common := persists done (k+more)
        rw [Nat.add_comm] at common
        have same := (persists all (n+1)).symm.trans common
        cases same
        obtain ⟨steps,hot⟩ := (tail p fold (base := base) (s := s) (m := bytes) p.done).1
        exact ⟨steps+1,s,by simpa only [Bulk.execute,iterate,step_] using hot,agree⟩

theorem backward (safe : Safe p base temps (initial c s m)) (fuel : Nat) :
    ∃ k, Together c.worker.params.length (Bulk.execute h fold base k (initial h s m))
      (Bulk.cold c base fuel (initial c s m)) := by
  rw [initial_eq p]
  cases done : Bulk.cold c base fuel (initial c s m) with
  | undefined => exact (safe.2.1 fuel done).elim
  | fault => exact (noFault p done).elim
  | running f => exact ⟨0,.pending⟩
  | returned =>
    obtain ⟨k,_,hot,same⟩ := reflect p fold .same safe done
    exact ⟨k,by rw [hot]; exact .returned (visible safe.1 same)⟩

end ViveProofs.Renderer.Objects.Bulk
