-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Delegation.Schedule

/-! # Service after a prefix of owned payload transfers

    The ordinary wait contract and the raw mailbox transfers
    discharge the model's additional identity checks. Pending
    invocations then have the original worker service bound. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving

open External (Needs Credit)
open Runnable (boot)
open Vive.Compiler.Correspondence.Scheduling (phase)

variable {σ : Type} {p : Checked} {contracts : Contracts} {env : Handles} {R : Relation σ}
  {mail : σ → Mailbox} {plan : Blocking.Plan p name src contracts} {bond : σ → Credit} {driver : Hosted.Driver σ}

private theorem first (all_ : Contacts rule e driver t s (xs++ys)) : Contacts rule e driver t s xs := by
  intro before i rest u v eq
  apply all_ (rest := rest ++ ys)
  simp only [eq,List.append_assoc,List.cons_append]

private theorem shrink {cert : Control.Certificate p name contracts} {r : Hosted.Request p a}
    (both : Agrees cert env (Joined contracts env mail R) who r host val after) (stored : Held contracts env (mail host)) :
    Agrees cert env R who r host val after := by
  intro _ _ _ reachable pick tracks named has
  have answer := both reachable pick tracks named ⟨has,stored⟩
  cases val with
  | none => exact answer.1
  | some =>
    obtain ⟨_,⟨linked,_⟩,values⟩ := answer
    exact ⟨_,linked,values⟩

theorem models (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Shipments plan env mail R bond driver cfg policy allow mem host ticks) :
    plan.models env R bond driver cfg policy allow mem host ticks := by
  intro xs i ys u z eq path id a req val next sel loc reply
  have says : Agrees plan.effects env (Joined contracts env mail R) ([]++id) req z.2 val next :=
    ships (prior eq path req sel loc reply)
  subst ticks
  obtain ⟨_,_,front,_⟩ := ran.take
  cases path.symm.trans front.run
  change Agrees _ _ _ _ _ _ _ _
  exact shrink says (stored need begin clear front (first prior))

theorem timely (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Shipments plan env mail R bond driver cfg policy allow mem host ticks)
    (live_ : phase t = .live)
    (poll : Polls (plan.worker.environment cfg policy allow bond) driver env R t w after (List.range' start (2^Waiting.depth t)) contracts) :
    Timely (plan.worker.environment cfg policy allow bond) driver t w after start :=
  Plan.timely need begin ran (models need begin clear ran prior) live_ poll

theorem recurrent (need : Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : R host {}) (clear : ∀ k, mail host k = none)
    (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (prior : Shipments plan env mail R bond driver cfg policy allow mem host ticks)
    (live_ : phase t = .live) (fair : Waiting.Recurrent select_)
    (poll : ∀ n, Polls (plan.worker.environment cfg policy allow bond) driver env R t w after (Fairness.interval select_ start n) contracts) :
    ∃ n, Serves (plan.worker.environment cfg policy allow bond) driver t w after (Fairness.interval select_ start n) :=
  Plan.recurrent need begin ran (models need begin clear ran prior) live_ fair poll

end Delegation

end ViveProofs.Concurrency.Blocking
