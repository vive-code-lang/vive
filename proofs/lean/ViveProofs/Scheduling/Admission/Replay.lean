-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Visit
import Vive.Compiler.Correspondence.Tasks.History.Record
import ViveProofs.Scheduling.Lexical.Inputs

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation Task World)
open Interleaving
open Vive.Compiler.Correspondence.Scheduling (driven)
open Vive.Compiler.Correspondence.Tasks.History (Stamp Recorded)

namespace Mask

def agrees (ds : Mask) (policy : RunPolicy) (log : List Stamp) := ∀ s ∈ log, ds.compatible policy s

/-- The replay is exact at every step, including every resume
    from a saved call and merge of an arbitrarily scheduled pair. -/
theorem replay {ds : Mask} {driver : Hosted.Driver σ} (closed : Closed p)
    (obs : Recorded (driven driver p cfg policy vote) Prod.fst t w ticks log u v)
    (fits : ds.agrees policy log) :
    Schedule.run (ds.graph p) cfg policy (ds.task t) w.1 ticks = .ok (ds.task u,v.1) ∧ v.2 = w.2 := by
  induction obs with
  | nil => exact ⟨rfl,rfl⟩
  | cons one more ih =>
    obtain ⟨start,eq⟩ := step closed one (fits _ List.mem_cons_self)
    obtain ⟨tail,host⟩ := ih (fun s h => fits s (List.mem_cons_of_mem _ h))
    rw [Schedule.run,start]
    exact ⟨tail,host.trans eq⟩

theorem closed (ds : Mask) (ok : Closed (ds.graph p)) : Closed p := by
  simpa [Closed,graph,Function.comp_def] using ok

open Vive.Compiler.Correspondence.Lexical (resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned inputTypes)

@[simp] theorem width (ds : Mask) (q : CheckedProc) : resultWidth (ds.proc q) = resultWidth q := by
  simp [resultWidth]

@[simp] theorem fits (ds : Mask) (q : CheckedProc) (xs) : aligned (ds.proc q) xs ↔ aligned q xs := by
  simp [aligned,inputTypes]

theorem boot (ds : Mask) (q : CheckedProc) (slots : Slots) (mem : Memory) :
    Runnable.boot (ds.proc q) slots mem = ds.pair (Runnable.boot q slots mem) := by
  simp [Runnable.boot,Authority.boot,Runnable.grants,Scheduler.boot,Scheduler.rootBanks,Machine.frame,pair,task,leaf,frame,stack]

end Mask

end ViveProofs.Scheduling.Admission
