-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Focused

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)


inductive Portion (act : Interference.Action σ) (a : Thread) (site : Parallel.Site) (l r : Job) (m : σ)
    (n : Nat) (f : Frame) (z : σ) : Prop where
  | left (here : Seeks act (l,m) n f z)
  | right (time : i+j=n) (done : Steps act (l,m) i (stop tag ls x)) (here : Seeks act (r,x) j f z)
  | resumed (time : i+j+(k+1)=n) (one : Steps act (l,m) i (stop tag ls x)) (two : Steps act (r,x) j (stop ok rs y))
      (tail : Seeks act (Confluence.resume a site tag ok ls rs,y) k f z)

variable {act : Interference.Action σ}

private theorem first_ (go : Move act 0 l m u x) (portion : Portion act a site u r x n f z) :
    Portion act a site l r m (n+1) f z := by
  have one : pulse act (l,m) (u,x) := go
  cases portion with
  | left path => exact .left (.before one path)
  | right len done tail => exact .right (by omega) (.next one done) tail
  | resumed len done re tail => exact .resumed (by omega) (.next one done) re tail

private theorem second_ (choice : Interference.turn 0 l r = .child .right)
    (go : Move act 0 r m u x) (portion : Portion act a site l u x n f z) :
    Portion act a site l r m (n+1) f z := by
  have one : pulse act (r,m) (u,x) := go
  obtain ⟨_,_,rfl⟩ := Serial.chose_right choice
  cases portion with
  | left path => exact path.none_.elim
  | right len done tail =>
    obtain ⟨rfl,eq⟩ := Serial.finished done
    cases eq
    exact .right (by omega) .stop (.before one tail)
  | resumed len done re tail =>
    obtain ⟨rfl,eq⟩ := Serial.finished done
    cases eq
    exact .resumed (by omega) .stop (.next one re) tail

/-- At a pending request the left-priority worker has
    reached either child or the continuation after the join. -/
theorem Seeks.portion (go : Seeks act (.join a site l r,m) n f z) : Portion act a site l r m n f z := by
  induction n generalizing l r m with
  | zero =>
    obtain ⟨_,path,pick_⟩ := go
    cases path
    rw [look] at pick_
    split at pick_
    · exact .left (.here pick_)
    · obtain ⟨_,_,rfl⟩ := Serial.chose_right (by assumption)
      exact .right rfl .stop (.here pick_)
    · contradiction
  | succ n ih =>
    obtain ⟨_,path,pick_⟩ := go
    cases path with
    | @next _ mid _ _ step rest =>
      obtain ⟨job_,after_⟩ := mid
      have next_ : Seeks act (job_,after_) n f z := ⟨_,rest,pick_⟩
      change Move act 0 (.join a site l r) m job_ after_ at step
      cases step with
      | collect => exact .resumed (by omega) .stop .stop next_
      | left _ act => exact first_ act (ih next_)
      | right choice act => exact second_ choice act (ih next_)

end ViveProofs.Scheduling.Admission.Dynamic.Engine
