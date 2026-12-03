-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Turns

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Task Activation World)
open Scheduling (Side Branch turn forms)

def Permits (p : Checked) (next : Activation → σ → Result (Task × σ)) (world : σ → World) :=
  ∀ a w u v, next a w = .ok (u,v) → Active p a (world w) u (world v)

variable {σ : Type} {next : Activation → σ → Result (Task × σ)} {world : σ → World}

theorem child {b : Branch} (take : b.selected tick src)
    (ok : Scheduler.visit next tick w (b.place src) = .ok (t,v)) :
    ∃ u, Scheduler.visit next (tick/2) w src = .ok (u,v) ∧ t = b.place u := by
  rw [b.visit take] at ok
  cases h : Scheduler.visit next (tick/2) w src with
  | error _ => rw [h] at ok; contradiction
  | ok val =>
    obtain ⟨u,h'⟩ := val
    rw [h] at ok
    cases ok
    exact ⟨u,rfl,rfl⟩

private theorem direct (ready : ∀ side, turn tick l r ≠ .child side)
    (ok : Scheduler.visit next tick w (.joining a site c l r) = .ok (t,v)) :
    Visit p addr (.joining a site c l r) (stamp addr tick (.joining a site c l r) t (world w) (world v)) t := by
  induction l using forms <;> induction r using forms
  all_goals try exact (ready _ rfl).elim
  all_goals rw [Scheduler.visit.eq_def] at ok
  all_goals first
    | (cases ok; first | exact .direct .faultL | exact .direct .faultR)
    | (obtain ⟨_,merge,ok⟩ := Result.bind_ok ok; cases ok; exact .direct (.merge merge))

/-- Every visit selects the same address as the concrete tick,
    including propagation and the turn that finishes a ready join. -/
theorem Permits.visit (permits : Permits p next world) (ok : Scheduler.visit next tick w s = .ok (t,v)) :
    Visit p addr s (stamp addr tick s t (world w) (world v)) t := by
  induction s generalizing tick t v addr with
  | active a => exact .direct (.frame (permits _ _ _ _ ok))
  | returned => cases ok; exact .direct .idle
  | joining a site c l r lh rh =>
    cases take : turn tick l r with
    | child side =>
      cases side with
      | left =>
        obtain ⟨u,h,rfl⟩ := child (b := ⟨a,site,c,.left,r⟩) take ok
        simp only [Branch.place,stamp,take]
        exact .left (lh h)
      | right =>
        obtain ⟨u,h,rfl⟩ := child (b := ⟨a,site,c,.right,l⟩) take ok
        simp only [Branch.place,stamp,take]
        exact .right (rh h)
    | propagate | collect => exact direct (by simp [take]) ok

/-- When the recorded visit starts at an active leaf, it retains
    the actual successor and external state of that leaf's step. -/
theorem at_leaf {a : Activation} (run : Scheduler.visit next tick w s = .ok (t,v))
    (hit : (stamp addr tick s t (world w) (world v)).before = .active a) :
    next a w = .ok ((stamp addr tick s t (world w) (world v)).after,v) := by
  induction s generalizing tick t addr with
  | active => cases hit; exact run
  | returned => cases hit
  | joining parent site c l r ihL ihR =>
    cases dir : turn tick l r with
    | child side =>
      cases side with
      | left =>
        obtain ⟨u,step,rfl⟩ := child (b := ⟨parent,site,c,.left,r⟩) dir run
        simp only [Branch.place,stamp,dir] at hit ⊢
        exact ihL step hit
      | right =>
        obtain ⟨u,step,rfl⟩ := child (b := ⟨parent,site,c,.right,l⟩) dir run
        simp only [Branch.place,stamp,dir] at hit ⊢
        exact ihR step hit
    | collect | propagate => cases t <;> simp [stamp,dir] at hit

open Interleaving.Hosted (select observe)

theorem hosted : Permits p (select driver p cfg policy allow) Prod.fst := by
  intro a ⟨w,b⟩ t ⟨v,u⟩ h
  have advance (ok : Interleaving.Hosted.advance driver p cfg policy a (w,b) = .ok (t,v,u)) : Active p a w t v := by
    change (observe _ _ _ _ _ _ _).map _ = _ at ok
    unfold Except.map at ok
    split at ok <;> try contradiction
    rename_i r _
    have event := r.property
    rw [Except.ok.inj ok] at event
    exact .supplied event
  unfold select at h
  split at h <;> split at h <;> first | exact advance h | skip
  all_goals
    unfold Except.map at h
    split at h <;> try contradiction
  all_goals
    rename_i x ok
    obtain ⟨_,_⟩ := x
    cases h
    exact .ran ok

end Vive.Compiler.Correspondence.Tasks.History
