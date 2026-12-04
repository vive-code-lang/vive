-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ongoing
import ViveProofs.Scheduling.Admission.Dynamic.Loops
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Turn

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}

open Deadline (Returns)

/-- A failing call becomes a repeatable wait when the driver
    postpones errors. Earlier successful turns are preserved. -/
theorem failed_forever (ready : (suspendErrors e).ready e.start e.initial) (error : Fails e msg) :
    ∃ b, (suspendErrors e).endless b := by
  obtain ⟨ticks,vote,bad⟩ := error
  obtain ⟨pre,i,_,t,s,_,run,err⟩ := run_failed.mp bad
  have reached : (suspendErrors e).Seen t s := ⟨pre,vote,defer_run run⟩
  let bits := record i t (vote i) (fixed true)
  have bad_ : e.step i s t bits = .error msg := recorded.trans err
  have on : phase t = .live := by cases t <;> first | rfl | cases bad_
  obtain ⟨_,_,step_⟩ := (reached.ready ready).now i bits
  rcases delayed_turn step_ with actual_ | ⟨rfl,rfl,off⟩
  · cases bad_.symm.trans actual_
  exact reached.loop on step_ off

theorem delayed_forever (go : e.endless b) : (suspendErrors e).endless b := by
  obtain ⟨states,votes,first_,decision,ok⟩ := go
  refine ⟨states,votes,first_,decision,fun i => ?_⟩
  obtain ⟨on,tick,path,tail⟩ := ok i
  exact ⟨on,tick,defer_step path,tail⟩

def Finite (e : Session σ) := ¬∃ b, e.endless b

def LeftTotal (e : Session σ) := ∀ b, ∃ n, Returns e b (List.replicate n 0)

theorem finite (model : Model (suspendErrors e) poll) (free : Movable (suspendErrors e) poll) (all : LeftTotal e) :
    Finite (suspendErrors e) := by
  intro bad
  obtain ⟨b,flow⟩ := (order_iff model free (fun _ => 0)).mp bad
  obtain ⟨n,t,s,r,path,stop_⟩ := all b
  exact stop_ ((Order.continues.mp flow) (delay_path path)).1

theorem awake (ready : (suspendErrors e).ready e.start e.initial) (limit : Finite (suspendErrors e)) :
    e.ready e.start e.initial := by
  intro ts f
  cases run : e.run ts (timed f) with
  | error msg => exact (limit (failed_forever ready ⟨ts,timed f,run⟩)).elim
  | ok val => exact ⟨val.1,val.2,run⟩

theorem still (ready : e.ready e.start e.initial) : Live (suspendErrors e) ts ↔ Live e ts := by
  constructor
  · rintro ⟨b,t,s,r,path,on⟩
    obtain ⟨_,_,_,go⟩ := ready.script ts b
    cases (delay_path go).unique path
    exact ⟨b,t,s,r,go,on⟩
  · exact fun ⟨b,t,s,r,go,on⟩ => ⟨b,t,s,r,delay_path go,on⟩

structure Balanced (e : Session σ) : Prop where
  ready : e.ready e.start e.initial
  shift : Live e ts → ys.length = ts.length → Live e ys

theorem balanced (c : Workers src p name target nominal) (fit : aligned c.proc xs) (service : Supplies p c.names d poll)
    (law : c.Permutable xs poll) (exhausted : LeftTotal (c.session d cfg policy xs m h)) :
    Balanced (c.session d cfg policy xs m h) := by
  let e := c.session d cfg policy xs m h
  have model : Model (suspendErrors e) (postponed poll) := c.coupled fit service.postpone
  have free : Movable (suspendErrors e) (postponed poll) := mobility c fit service.postpone law.2 law.1
  have holds : (suspendErrors e).ready e.start e.initial := c.available fit service.postpone.replies (accepts d)
  have ready := awake holds (finite model free exhausted)
  exact ⟨ready,fun on eq => (still ready).mp (living model free ((still ready).mpr on) eq)⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
