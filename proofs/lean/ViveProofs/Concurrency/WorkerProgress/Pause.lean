-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Service

/-! # Waits in the physical worker tree

    A waiting turn visits an internal protocol or a provider.
    It preserves the exact task and world. A provider can also
    change its private state while it waits. -/
namespace ViveProofs.Concurrency.WorkerProgress
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open External (Session History)
open Blocking (Executes)
open Waiting (blocked)

variable {σ : Type} {e : Session σ} {d : Driver σ}

inductive Pause (e : Session σ) (d : Driver σ) (t : Task) (w : World) (i : Nat) : σ → σ → Prop where
  | internal (wait : blocked e.cfg w.protocols t i) (known : History e d t (w,host) [i] t (w,host)) :
      Pause e d t w i host host
  | external (wait : Blocking.Suspends e d t w i host next) : Pause e d t w i host next

theorem Pause.history (h : Pause e d t w i host next) : History e d t (w,host) [i] t (w,next) := by
  cases h with
  | internal _ known => exact known
  | external wait => exact wait.history

theorem Pause.inactive (h : Pause e d t w i host next) : ¬Executes e d i t w host := by
  rintro ⟨can,answer,_⟩
  cases h with
  | internal wait => cases can.symm.trans wait
  | external pause =>
    obtain ⟨_,seen,ret,_⟩ := pause
    obtain ⟨_,_,got⟩ := answer seen
    cases ret.symm.trans got

inductive Delay (e : Session σ) (d : Driver σ) (t : Task) (w : World) : σ → List Nat → σ → Prop where
  | empty : Delay e d t w host [] host
  | step (wait : Pause e d t w i host next) (rest : Delay e d t w next xs after) :
      Delay e d t w host (i::xs) after

theorem Delay.history (h : Delay e d t w host ticks after) : History e d t (w,host) ticks t (w,after) := by
  induction h with
  | empty => exact .empty
  | step h _ ih => exact h.history.append ih

theorem Delay.provider (h : Blocking.Delayed e d t w host ticks after) : Delay e d t w host ticks after := by
  induction h with
  | empty => exact .empty
  | step pause _ ih => exact .step (.external pause) ih

def Served (e : Session σ) (d : Driver σ) (t : Task) (w : World) (host : σ) (order : List Nat) :=
  ∃ xs i ys next, order = xs++i::ys ∧ Delay e d t w host xs next ∧ Executes e d i t w next

def Timely (e : Session σ) (d : Driver σ) (t : Task) (w : World) (host : σ) (start : Nat) :=
  ∃ k < 2^Waiting.depth t, ∃ next, Delay e d t w host (List.range' start k) next ∧ Executes e d (start+k) t w next

theorem Served.provider (h : Blocking.Serves e d t w host order) : Served e d t w host order := by
  obtain ⟨_,_,_,_,order,wait,ok⟩ := h
  exact ⟨_,_,_,_,order,Delay.provider wait,ok⟩

theorem Served.stock (h : Served e d t w host (List.range' start (2^Waiting.depth t))) : Timely e d t w host start := by
  obtain ⟨xs,i,ys,next,eq,delay,move⟩ := h
  obtain ⟨bound,span,rfl⟩ := Fairness.slot eq
  exact ⟨xs.length,bound,next,by rwa [←span],move⟩

theorem Timely.provider (h : Blocking.Timely e d t w host start) : Timely e d t w host start := by
  obtain ⟨_,bound,_,wait,ok⟩ := h
  exact ⟨_,bound,_,Delay.provider wait,ok⟩

end ViveProofs.Concurrency.WorkerProgress
