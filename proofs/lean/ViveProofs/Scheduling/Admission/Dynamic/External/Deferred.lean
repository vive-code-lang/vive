-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Active
import ViveProofs.Concurrency.External.Visit
import Vive.Core.Reference.Interleaving.Runnable.Plan

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Provider.Replay (Request request?)

/-- For the proof of worker progress on internal turns, defer
    a failing poll while retaining its state. Every successful
    real prefix occurs in this auxiliary execution. -/
def deferred (driver_ : Hosted.Driver σ) : Hosted.Driver σ := fun proc args m state =>
  match driver_ proc args m state with
  | .error _ => .ok (none,state)
  | .ok v => .ok v

theorem accepts (d : Hosted.Driver σ) : Runnable.Accepts p names (deferred d) := by
  intro q _ _ args _ m x
  unfold deferred
  cases d q.decl args m x <;> rfl

theorem respondent (ans : Hosted.Respondent p names d) : Hosted.Respondent p names (deferred d) := by
  intro n mem q sel native args m h out k run ready
  unfold deferred at run
  cases at_ : d q.decl args m h <;> rw [at_] at run
  · cases run
  cases run
  exact ans n mem q sel native args m h out k at_ ready

private theorem next_ {r : ViveProofs.Concurrency.External.Request} (h : r.reply d x = .ok v) : r.reply (deferred d) x = .ok v := by
  change d _ _ _ _ = _ at h
  simp [ViveProofs.Concurrency.External.Request.reply,deferred,h]

theorem defer_step (ran : Hosted.step d p cfg policy i s t admit = .ok (u,z)) :
    Hosted.step (deferred d) p cfg policy i s t admit = .ok (u,z) := by
  obtain ⟨w,h⟩ := s
  obtain ⟨n,k⟩ := z
  obtain ⟨⟨_,_,_⟩,look⟩ := ViveProofs.Concurrency.External.probe ran
  cases ViveProofs.Concurrency.External.interaction look with
  | local_ go => rw [go d h] at ran; rw [go (deferred d) h]; exact ran
  | @call _ r _ call run =>
    rw [run d h] at ran
    rw [run (deferred d) h]
    cases v : r.reply d h <;> rw [v] at ran
    · contradiction
    rw [next_ v]
    exact ran

theorem defer_run (r : Hosted.run d p cfg policy t s ticks vote = .ok (u,z)) :
    Hosted.run (deferred d) p cfg policy t s ticks vote = .ok (u,z) := by
  induction ticks generalizing s t with
  | nil => exact r
  | cons i _ ih =>
    obtain ⟨⟨_,_⟩,one,next_⟩ := Result.bind_ok r
    rw [Hosted.run,defer_step one]
    exact ih next_

theorem same_active {a : Activation}
    (ok : ∀ q : Request p a.frame, (d q.callee.decl q.values s.1.memory s.2).isOk) :
    Hosted.select d p cfg policy vote a s = Hosted.select (deferred d) p cfg policy vote a s := by
  obtain ⟨w,h⟩ := s
  cases query : request? p a.frame with
  | none => rw [select_empty query,select_empty query]
  | some q =>
    have ask (v : Hosted.Driver σ) (s : σ) := ViveProofs.Concurrency.External.uses (a := a) (w := w) (cfg := cfg) (policy := policy)
      (tick := 0) (admit := vote) q.site q.prepared q.found q.native v s
    change Hosted.step d p cfg policy 0 _ (.active a) vote = Hosted.step (deferred d) p cfg policy 0 _ (.active a) vote
    rw [ask d h,ask (deferred d) h]
    have good := ok q
    cases go : d q.callee.decl q.values w.memory h
    · rw [go] at good; cases good
    simp [ViveProofs.Concurrency.External.Request.reply,deferred,go]

theorem same_turn (ok : ∀ a, pick i t = some a → ∀ q : Request p a.frame, (d q.callee.decl q.values s.1.memory s.2).isOk) :
    take d p cfg policy i s t bits = take (deferred d) p cfg policy i s t bits :=
  (Route.self i t).visit (fun a h => same_active (ok a h))

end ViveProofs.Scheduling.Admission.Dynamic.External
