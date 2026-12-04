-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Locate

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
open Machine (Frame Continuation)
open Provider.Replay (Request)
open Confluence (Job Thread)
open Serial (current Steps Known)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)

/-- At a boundary outside a fork the actual root has one
    live activation. Its caller stack and supplied state
    describe the pending operation exactly. -/
def At (e : Session σ) (bits : Bits) (ticks : List Nat) (f : Frame) (stack : List Continuation) (x : Store σ) :=
  ∃ a w, e.path bits ticks (.active a) (w,x.2.2) x.2.1 ∧ a.frame = f ∧ a.stack = stack ∧ w.memory = x.1

variable {e : Session σ} {poll : Poller σ} {f : Frame} {x y : Store σ}

theorem from_snapshot (run : e.path bits ticks task s r) (same : snapshot task s r = current f ks x) :
    At e bits ticks f ks x := by
  obtain ⟨w,h⟩ := s
  obtain ⟨base,val⟩ := Prod.mk.inj same
  cases task with
  | active a =>
    obtain ⟨f1,stack⟩ := Thread.mk.inj (Job.live.inj base)
    cases val
    exact ⟨a,w,run,f1,stack,rfl⟩
  | returned | joining => cases base

theorem at_left (ok : Model e poll) :
    At e bits (List.replicate n 0) f ks x ↔ Steps (act e poll) (snapshot e.start e.initial bits) n (current f ks x) := by
  constructor
  · rintro ⟨a,w,run,rfl,rfl,mem⟩
    obtain ⟨i,_,time,route,_⟩ := ok.walk (P := (· = 0)) (R := Projection.follows (act e poll) 0)
      (fun h _ go => by cases h; exact go) run (fun i h => (List.mem_replicate.mp h).2) e.initial_seen
    rw [time rfl,List.length_replicate] at route
    change Steps _ _ _ (current _ _ (w.memory,x.2)) at route
    rw [mem] at route
    exact route
  · intro path
    obtain ⟨task,⟨w,h⟩,r,run,same,_⟩ := ok.realize e.initial_seen path
    exact from_snapshot run same

variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (service : Supplies p c.names d poll)
  (yes : Runnable.Accepts p c.names d)
include c fit service yes

/-- Every active state that can issue a supplier call occurs
    on a serial polling prefix iff a real left-priority host
    reaches that state, before the answer is available. -/
theorem Workers.at_request (external_ : outside p) (query : Request p f) :
    (∃ n, (engine poll).Path p policy (entry c.proc xs) [] x n f stack y) ↔
      ∃ n, At (c.session d cfg policy xs x.1 x.2.2) x.2.1 (List.replicate n 0) f stack y := by
  have known : Known p (entry c.proc xs) [] := Known.entry (selected c.toSequential)
  have set_ : Engine.Located p f := located external_ query
  have ready : Model (c.session d cfg policy xs x.1 x.2.2) poll := c.model fit service yes
  simp only [at_left ready]
  exact Engine.path_iff c.replayable c.local_ known set_

end ViveProofs.Scheduling.Admission.Dynamic.External
