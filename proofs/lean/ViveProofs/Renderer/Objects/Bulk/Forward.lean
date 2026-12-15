-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Steps

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

theorem initial_eq (p : Pair h c) : initial h s m = initial c s m := by
  simp [initial,p.entry,p.locals]

theorem simulate (aligned : Aligned p x y) (safe : Safe p base y) (fuel : Nat) :
    ∃ k, Together sameStorage (Bulk.execute h base fuel x) (Bulk.cold c base k y) := by
  induction fuel generalizing x y with
  | zero =>
    cases aligned <;> exact ⟨0,.pending ⟨rfl,rfl⟩⟩
  | succ n ih =>
    cases aligned with
    | same =>
      rcases ordinaryStep p safe with ⟨_,_,a,b,pair,ok⟩ | ⟨_,_,_,a,b⟩
      · obtain ⟨k,match_⟩ := ih pair ok
        exact ⟨k+1,by simpa only [Bulk.execute,Bulk.cold,iterate,a,b] using match_⟩
      · refine ⟨1,?_⟩
        simp only [Bulk.execute,Bulk.cold,iterate,a,b]
        exact .returned
    | entry =>
      obtain ⟨f,step_,k,path⟩ := enter p safe
      obtain ⟨j,match_⟩ := ih .same (safe.after path)
      refine ⟨k+j,?_⟩
      rw [follow path]
      simpa only [Bulk.execute,iterate,step_] using match_

end ViveProofs.Renderer.Objects.Bulk
