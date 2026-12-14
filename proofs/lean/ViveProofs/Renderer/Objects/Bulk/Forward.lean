-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Steps

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

theorem Matched.visible (match_ : Matched temps x y) (private_ : ∀ i ∈ temps, arity ≤ i) : Together arity x y := by
  cases match_ with
  | pending => exact .pending
  | returned same => exact .returned (Bulk.visible private_ same)

theorem initial_eq (p : Pair h c) : initial h s m = initial c s m := by
  simp [initial,p.entry,p.locals]

theorem simulate (exit : p.copyReply temps) (aligned : Aligned p x y) (safe : Safe p base temps y) (fuel : Nat) :
    ∃ k, Matched temps (Bulk.execute h base fuel x) (Bulk.cold c base k y) := by
  induction fuel generalizing x y with
  | zero =>
    cases aligned <;> exact ⟨0,.pending (fun _ _ => rfl)⟩
  | succ n ih =>
    cases aligned with
    | same =>
      rcases ordinaryStep p safe with ⟨_,_,a,b,pair,ok⟩ | ⟨_,_,_,a,b⟩
      · obtain ⟨k,match_⟩ := ih pair ok
        exact ⟨k+1,by simpa only [Bulk.execute,Bulk.cold,iterate,a,b] using match_⟩
      · refine ⟨1,?_⟩
        simp only [Bulk.execute,Bulk.cold,iterate,a,b]
        exact .returned (fun _ _ => rfl)
    | entry =>
      rcases enter p safe with ⟨f,step_,k,path⟩ | ⟨copy,s,t,m,step_,⟨k,path⟩,agree⟩
      · obtain ⟨j,match_⟩ := ih .same (safe.after path)
        refine ⟨k+j,?_⟩
        rw [follow path]
        simpa only [Bulk.execute,iterate,step_] using match_
      · simp only [Bulk.execute,iterate,step_]
        change ∃ k, Matched temps (Bulk.execute h base n ⟨p.gate.finish,s,m⟩) (Bulk.cold c base k _)
        exact ⟨k+n,by rw [follow path]; exact tail p (exit copy) (safe.after path) agree n⟩

theorem forward (exit : p.copyReply temps) (safe : Safe p base temps (initial c s m)) (fuel : Nat) :
    ∃ k, Together c.worker.params.length (Bulk.execute h base fuel (initial h s m))
      (Bulk.cold c base k (initial c s m)) := by
  rw [initial_eq p]
  obtain ⟨k,match_⟩ := simulate p exit .same safe fuel
  exact ⟨k,match_.visible safe.1⟩

end ViveProofs.Renderer.Objects.Bulk
