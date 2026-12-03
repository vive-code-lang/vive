-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Opportunity
import ViveProofs.Concurrency.Blocking.Service

/-! # Progress under the single-lock discipline

    Following the actual clock, a pending poll can only suspend
    at an acquisition when some lock is held. The owning actor
    can run. The next round contains its priority, and each
    preceding suspension keeps the same tree and held count. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Blocking (Sweeps Serves Timely Delayed Executes)
open External (Session)
open Vive.Compiler.Correspondence.Scheduling (phase)

variable {σ : Type} {e : Session σ} {count : σ → Nat} {driver : Driver σ} {host : σ}

def Polls (e : Session σ) (d : Driver σ) (count : σ → Nat) (t : Task) (w : World) (host : σ) (order : List Nat) :=
  ∀ {xs i ys before}, order = xs++i::ys → Delayed e d t w host xs before →
    ∀ {r}, e.inspect i t w = .ok (t,w,some r) →
      ∃ val after, r.reply d before = .ok (val,after) ∧ e.permits r before val after ∧
        (val = none → count after = count before ∧ ¬Eligible (count before) r)

theorem Polls.serves (poll : Polls e driver count t w host ticks) (valid : External.Valid e t (w,host))
    (internal : ∀ i, Waiting.blocked e.cfg w.protocols t i = false)
    (yes : ∃ i ∈ ticks, Enabled e (count host) t w i) : Serves e driver t w host ticks := by
  obtain ⟨turn,mem,enabled⟩ := yes
  apply Blocking.seek (P := fun h => count h = count host) mem rfl
  intro xs i ys before eq delay same
  cases (delay.history.valid valid).next i with
  | move seen => exact .inl (Blocking.internal seen (internal i))
  | request seen =>
    obtain ⟨val,after,reply,allowed,waiting⟩ := poll eq delay seen
    cases val with
    | some => exact .inl (Blocking.delivered seen reply allowed (internal i))
    | none =>
      obtain ⟨kept,off⟩ := waiting rfl
      refine .inr ⟨after,⟨_,seen,reply,allowed⟩,?_,kept.trans same⟩
      intro h
      subst turn
      rw [same] at off
      exact off (enabled seen)

variable {p : Checked} {plan : Plan p name src} {bond : σ → External.Credit}

theorem Plan.serves (needs : External.Needs plan.worker.method p plan.worker.root args mem (bond host))
    (start : count host = 0)
    (ran : plan.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (accounted : plan.transfers count bond driver cfg policy allow args mem host ticks)
    (live_ : phase t = .live)
    (sweep : Sweeps (fun i => i ∈ order) t)
    (poll : Polls (plan.worker.environment cfg policy allow bond) driver count t w after order) :
    Serves (plan.worker.environment cfg policy allow bond) driver t w after order :=
  poll.serves ((Fairness.initial needs).after ran).valid (Plan.nonblocking ran) (Plan.offer needs start ran accounted live_ sweep)

theorem Plan.timely (needs : External.Needs plan.worker.method p plan.worker.root args mem (bond host))
    (start : count host = 0)
    (ran : plan.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (accounted : plan.transfers count bond driver cfg policy allow args mem host ticks)
    (live_ : phase t = .live)
    (poll : Polls (plan.worker.environment cfg policy allow bond) driver count t w after (List.range' first (2^Waiting.depth t))) :
    Timely (plan.worker.environment cfg policy allow bond) driver t w after first := by
  have safe := (Fairness.initial needs).tree ran live_
  obtain ⟨xs,i,ys,host',eq,delay,move⟩ := Plan.serves needs start ran accounted live_ (Blocking.bounded safe first) poll
  obtain ⟨bound,span,rfl⟩ := Fairness.slot eq
  exact ⟨xs.length,bound,host',by rwa [←span],move⟩

theorem Plan.recurrent (needs : External.Needs plan.worker.method p plan.worker.root args mem (bond host))
    (start : count host = 0)
    (ran : plan.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (accounted : plan.transfers count bond driver cfg policy allow args mem host ticks)
    (live_ : phase t = .live)
    (fair : Waiting.Recurrent selector)
    (poll : ∀ n, Polls (plan.worker.environment cfg policy allow bond) driver count t w after (Fairness.interval selector first n)) :
    ∃ n, Serves (plan.worker.environment cfg policy allow bond) driver t w after (Fairness.interval selector first n) := by
  have safe := (Fairness.initial needs).tree ran live_
  obtain ⟨_,⟨k,rfl⟩,yes⟩ := Plan.offer needs start ran accounted live_ (Blocking.recurs fair safe first)
  refine ⟨k+1,Polls.serves (poll _) ((Fairness.initial needs).after ran).valid (Plan.nonblocking ran) ⟨selector (first+k),?_,yes⟩⟩
  exact List.mem_map.mpr ⟨first+k,List.mem_range'.mpr ⟨k,by omega,by omega⟩,rfl⟩

end ViveProofs.Concurrency.Locking
