-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Steps

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

/-- A reached hot prefix has the same heap and slots as a reached cold
    prefix, except for the unobserved temporary after a complete copy. -/
inductive Matched (temp : Nat) : Status → Status → Prop where
  | pending (same : Outside temp s t) : Matched temp (.running ⟨a,s,m⟩) (.running ⟨b,t,m⟩)
  | returned (same : Outside temp s t) : Matched temp (.returned ok s m) (.returned ok t m)

theorem Matched.visible (match_ : Matched p.cycle.temp x y) : Together c.worker.params.length x y := by
  cases match_ with
  | pending => exact .pending
  | returned same => exact .returned (Bulk.visible p same)

theorem initial_eq (p : Pair h c) : initial h s m = initial c s m := by
  simp [initial,p.entry,p.locals]

theorem simulate (aligned : Aligned p x y) (safe : Safe p.cycle base y) (fuel : Nat) :
    ∃ k, Matched p.cycle.temp (Bulk.execute h base fuel x) (Machine.execute c base k y) := by
  induction fuel generalizing x y with
  | zero =>
    cases aligned <;> exact ⟨0,.pending (fun _ _ => rfl)⟩
  | succ n ih =>
    cases aligned with
    | same =>
      rcases ordinaryStep p safe with ⟨_,_,a,b,pair,ok⟩ | ⟨_,_,_,a,b⟩
      · obtain ⟨k,match_⟩ := ih pair ok
        exact ⟨k+1,by simpa only [Bulk.execute,Machine.execute,a,b] using match_⟩
      · refine ⟨1,?_⟩
        simp only [Bulk.execute,Machine.execute,a,b]
        exact .returned (fun _ _ => rfl)
    | entry =>
      rcases enter p safe with fallback | ⟨s,t,m,step_,⟨k,path⟩,agree⟩
      · simpa only [Bulk.execute,fallback] using ih .same safe
      · simp only [Bulk.execute,step_]
        rcases (tail p (base := base) (s := s) (m := m) p.done).2 n with done | ⟨l,at_⟩
        · obtain ⟨more,ret⟩ := walk (base := base) (s := t) (m := m) p.cycle.done rfl
          refine ⟨k+more,?_⟩
          rw [follow path,ret,done]
          exact .returned agree
        · exact ⟨k,by rw [at_,path]; exact .pending agree⟩

theorem forward (safe : Safe p.cycle base (initial c s m)) (fuel : Nat) :
    ∃ k, Together c.worker.params.length (Bulk.execute h base fuel (initial h s m))
      (Machine.execute c base k (initial c s m)) := by
  rw [initial_eq p]
  obtain ⟨k,match_⟩ := simulate p .same safe fuel
  exact ⟨k,match_.visible p⟩

end ViveProofs.Renderer.Objects.Bulk
