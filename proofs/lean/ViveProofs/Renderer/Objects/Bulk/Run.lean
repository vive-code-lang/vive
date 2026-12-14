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
theorem reflect (exit : p.returns temps) (aligned : Aligned p x y) (safe : Safe p base temps y)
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
      · have more := persists done k
        rw [Nat.add_comm,follow path] at more
        have equal := tail p fold exit (safe.after path) agree (n+1)
        rw [more] at equal
        generalize hot : Bulk.execute h fold base (n+1) _ = final_ at equal
        cases equal with
        | returned same =>
          exact ⟨n+2,_,by simpa only [Bulk.execute,iterate,step_] using hot,same⟩

theorem backward (exit : p.returns temps) (safe : Safe p base temps (initial c s m)) (fuel : Nat) :
    ∃ k, Together c.worker.params.length (Bulk.execute h fold base k (initial h s m))
      (Bulk.cold c base fuel (initial c s m)) := by
  rw [initial_eq p]
  cases done : Bulk.cold c base fuel (initial c s m) with
  | undefined => exact (safe.2.1 fuel done).elim
  | fault => exact (noFault p done).elim
  | running f => exact ⟨0,.pending⟩
  | returned =>
    obtain ⟨k,_,hot,same⟩ := reflect p fold exit .same safe done
    exact ⟨k,by rw [hot]; exact .returned (visible safe.1 same)⟩

end ViveProofs.Renderer.Objects.Bulk
