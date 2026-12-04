-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Steps

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c) (fold : Bool)

/-- A reached hot prefix has the same heap and slots as a reached cold
    prefix, except for the private temporaries after a complete transfer. -/
inductive Matched (temps : List Nat) : Status → Status → Prop where
  | pending (same : Outside temps s t) : Matched temps (.running ⟨a,s,m⟩) (.running ⟨b,t,m⟩)
  | returned (same : Outside temps s t) : Matched temps (.returned ok s m) (.returned ok t m)

theorem Matched.visible (match_ : Matched temps x y) (private_ : ∀ i ∈ temps, arity ≤ i) : Together arity x y := by
  cases match_ with
  | pending => exact .pending
  | returned same => exact .returned (Bulk.visible private_ same)

theorem initial_eq (p : Pair h c) : initial h s m = initial c s m := by
  simp [initial,p.entry,p.locals]

theorem simulate (aligned : Aligned p x y) (safe : Safe p base temps y) (fuel : Nat) :
    ∃ k, Matched temps (Bulk.execute h fold base fuel x) (Bulk.cold c base k y) := by
  induction fuel generalizing x y with
  | zero =>
    cases aligned <;> exact ⟨0,.pending (fun _ _ => rfl)⟩
  | succ n ih =>
    cases aligned with
    | same =>
      rcases ordinaryStep p fold safe with ⟨_,_,a,b,pair,ok⟩ | ⟨_,_,_,a,b⟩
      · obtain ⟨k,match_⟩ := ih pair ok
        exact ⟨k+1,by simpa only [Bulk.execute,Bulk.cold,iterate,a,b] using match_⟩
      · refine ⟨1,?_⟩
        simp only [Bulk.execute,Bulk.cold,iterate,a,b]
        exact .returned (fun _ _ => rfl)
    | entry =>
      rcases enter p fold safe with fallback | ⟨s,t,m,step_,⟨k,path⟩,agree⟩
      · simpa only [Bulk.execute,iterate,fallback] using ih .same safe
      · simp only [Bulk.execute,iterate,step_]
        change ∃ k, Matched temps (Bulk.execute h fold base n ⟨p.gate.finish,s,m⟩) (Bulk.cold c base k _)
        rcases (tail p fold (base := base) (s := s) (m := m) p.done).2 n with done | ⟨l,at_⟩
        · obtain ⟨more,ret⟩ := walk (base := base) (s := t) (m := m) p.coldDone rfl
          refine ⟨k+more,?_⟩
          rw [follow path,ret,done]
          exact .returned agree
        · exact ⟨k,by rw [at_,path]; exact .pending agree⟩

theorem forward (safe : Safe p base temps (initial c s m)) (fuel : Nat) :
    ∃ k, Together c.worker.params.length (Bulk.execute h fold base fuel (initial h s m))
      (Bulk.cold c base k (initial c s m)) := by
  rw [initial_eq p]
  obtain ⟨k,match_⟩ := simulate p fold .same safe fuel
  exact ⟨k,match_.visible safe.1⟩

end ViveProofs.Renderer.Objects.Bulk
