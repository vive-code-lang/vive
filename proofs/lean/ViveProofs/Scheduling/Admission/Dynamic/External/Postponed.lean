-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Isolation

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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}

/-- For reasoning about completions, a failing poll can be
    represented as waiting forever with its state frozen. -/
def postponed (poll : Poller σ) : Poller σ := fun leaf args m x =>
  match poll leaf args m x with
  | .ok r => .ok r
  | .error _ => .ok (none,x)

theorem postpones (poll : Poller σ) : NoErrors (postponed poll) := by
  intro a b m x
  unfold postponed
  cases poll _ _ _ _ <;> rfl

theorem retained (no : NoErrors poll) : postponed poll = poll := by
  funext a b m x
  have good := no a b m x
  unfold postponed
  cases h : poll a b m x
  · rw [h] at good; cases good
  · rfl

theorem same_reply (poll : Poller σ) : immediate (postponed poll) = immediate poll := by
  funext name args m h v k
  unfold immediate postponed
  cases poll _ _ _ _ <;> simp

theorem delayed_reply (go : poll key args m x = .ok v) : postponed poll key args m x = .ok v := by simp [postponed,go]

private theorem stay (wait : postponed poll key args m x = .ok (none,t)) : poll key args m x = .ok (none,t) ∨ x = t := by
  cases h : poll key args m x <;> simp [postponed,h] at wait <;> simp [wait]

private theorem resumes (hit : Settles (postponed poll key args m) s_ val z_) : Settles (poll key args m) s_ val z_ := by
  induction hit with
  | reply go =>
    apply Settles.reply
    change immediate (postponed poll) .. at go
    rw [same_reply] at go
    exact go
  | wait wait_ _ ih =>
    rcases stay wait_ with real|rfl
    · exact .wait real ih
    · exact ih

private theorem delays (hit : Settles (poll key args m) s_ val z_) : Settles (postponed poll key args m) s_ val z_ := by
  induction hit with
  | reply r => exact .reply (delayed_reply r)
  | wait w _ ih => exact .wait (delayed_reply w) ih

theorem same_value (poll : Poller σ) : settled (postponed poll) = settled poll := by
  funext key args m x v y
  exact propext ⟨resumes,delays⟩

theorem Supplies.postpone (h : Supplies p names d poll) : Supplies p names (deferred d) (postponed poll) where
  linked := by
    intro _ _ _ found native
    funext args m x
    unfold postponed deferred
    rw [h.linked found native]
    cases poll _ _ _ _ <;> rfl
  words := by rw [same_reply]; exact h.words
  replies := respondent h.replies

theorem Portable.postpone (h : Portable poll) : Portable (postponed poll) := by
  intro key args m x n
  unfold postponed
  rw [h key args m x n]
  cases poll _ _ _ _ <;> rfl

end ViveProofs.Scheduling.Admission.Dynamic.External
