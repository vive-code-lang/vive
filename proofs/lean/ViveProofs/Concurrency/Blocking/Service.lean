-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Polling
import ViveProofs.Concurrency.Fairness.Stock

/-! # Progress along the actual clock

    A sequence of pending polls leaves the original tree and shared
    store intact. Starting at a live tree, the first non-waiting
    turn appears inside one stock round. A recurrent selector also
    reaches such a turn. Provider premises stop at that first turn. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles)
open Vive.Compiler.Correspondence.Scheduling (phase)
open External (Session)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {driver : Hosted.Driver σ} {rel : Relation σ}
  {p : Checked} {plan : Plan p name src contracts} {env : Handles} {bond : σ → External.Credit} {host : σ}

theorem recurs (fair : Waiting.Recurrent choose_) (safe : Routing.clean t) (start : Nat) :
    Sweeps (fun i => ∃ k, choose_ (start+k) = i) t := by
  intro id child here live
  let xs := path id
  obtain ⟨k,hit⟩ := fair xs.length start (Fairness.lane xs)
  change choose_ (start+k) % Fairness.period xs = Fairness.lane xs % Fairness.period xs at hit
  rw [Nat.mod_eq_of_lt (Fairness.lane_lt xs)] at hit
  exact ⟨_,⟨k,rfl⟩,Fairness.selects safe here live hit⟩

theorem bounded (safe : Routing.clean t) (start : Nat) :
    Sweeps (fun i => i ∈ List.range' start (2^Waiting.depth t)) t := by
  intro _ _ here live_
  obtain ⟨i,⟨lo,hi⟩,pick⟩ := window_sweeps safe start here live_
  exact ⟨i,List.mem_range'.mpr ⟨i-start,by omega,by omega⟩,pick⟩

def Timely (e : Session σ) (driver : Hosted.Driver σ) (t : Task) (w : World) (host : σ) (start : Nat) :=
  ∃ wait < 2^Waiting.depth t, ∃ after, Delayed e driver t w host (List.range' start wait) after ∧
    Executes e driver (start+wait) t w after

theorem Plan.serves (need : External.Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) (live_ : phase t = .live)
    (sweep_ : Sweeps (fun i => i ∈ order) t)
    (poll : Polls (plan.worker.environment cfg policy allow bond) driver env rel t w after order contracts) :
    Serves (plan.worker.environment cfg policy allow bond) driver t w after order := by
  obtain ⟨_,same,local_,enabled⟩ := Plan.sweep need begin ran model live_ sweep_
  exact poll.serves same ((Fairness.initial need).after ran).valid local_ enabled

theorem Plan.timely (need : External.Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) (live_ : phase t = .live)
    (poll : Polls (plan.worker.environment cfg policy allow bond) driver env rel t w after (List.range' start (2^Waiting.depth t)) contracts) :
    Timely (plan.worker.environment cfg policy allow bond) driver t w after start := by
  have safe := (Fairness.initial need).tree ran live_
  obtain ⟨xs,i,ys,host',eq,delay,move⟩ := Plan.serves need begin ran model live_ (bounded safe start) poll
  obtain ⟨bound,span,rfl⟩ := Fairness.slot eq
  exact ⟨xs.length,bound,host',by rwa [←span],move⟩

theorem Plan.recurrent (need : External.Needs plan.worker.method p plan.worker.root env.inputs mem (bond host))
    (begin : rel host {}) (ran : plan.worker.history bond driver cfg policy allow env.inputs mem host ticks t w after)
    (model : plan.models env rel bond driver cfg policy allow mem host ticks) (live_ : phase t = .live)
    (fair : Waiting.Recurrent select_)
    (poll : ∀ n, Polls (plan.worker.environment cfg policy allow bond) driver env rel t w after (Fairness.interval select_ start n) contracts) :
    ∃ n, Serves (plan.worker.environment cfg policy allow bond) driver t w after (Fairness.interval select_ start n) := by
  have safe := (Fairness.initial need).tree ran live_
  obtain ⟨_,same,local_,i,⟨k,rfl⟩,yes⟩ := Plan.sweep need begin ran model live_ (recurs fair safe start)
  refine ⟨k+1,Polls.serves (poll _) same ((Fairness.initial need).after ran).valid local_ ⟨select_ (start+k),?_,yes⟩⟩
  exact List.mem_map.mpr ⟨start+k,List.mem_range'.mpr ⟨k,by omega,by omega⟩,rfl⟩

end ViveProofs.Concurrency.Blocking
