-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Budget.Minimum
import Vive.Core.Reference.Interleaving.Execute
import Vive.Core.Reference.Scheduler

namespace ViveProofs.HostEntry.Budget
open Vive.Core Reference

open Interleaving

def machineFuel (_ : Nat) := "value execution exhausted its instruction fuel"

def schedulerFuel (n : Nat) := s!"execution has not returned after {n} steps"

private theorem machine_earlier {g : Checked} : Earlier (fun n => Machine.exec g p n f stack m) machineFuel := by
  intro result i j done less
  induction j generalizing i f stack m with
  | zero => cases done
  | succ j ih =>
    cases i with
    | zero => exact .inr rfl
    | succ i =>
      obtain ⟨next,advance,rest⟩ := Result.bind_ok done
      simp only [Machine.exec,advance,bind,Except.bind]
      cases next with
      | stop => exact .inl rest
      | next f stack m => exact ih rest (by omega)

theorem machine (done : Machine.exec graph policy n f stack m = .ok result) :
    ∃ k, Exact (fun n => Machine.exec graph policy n f stack m) machineFuel result k :=
  minimum (fun ok more => Machine.exec_mono ok more) machine_earlier done

private theorem scheduler_earlier :
    Earlier (fun n => Scheduler.execute graph proc slots grants cfg policy n mem) schedulerFuel := by
  intro result i j done less
  obtain ⟨stop,hs,bs,w,steps,rfl⟩ := Schedule.executed_iff.mp done
  have time : j = i + (j-i) := by omega
  rw [time,List.range_add,Schedule.run_append] at steps
  obtain ⟨⟨t,u⟩,pre,post⟩ := Result.bind_ok steps
  dsimp only at pre post
  dsimp only
  rw [Schedule.execute_eq]
  simp only [pre,bind,Except.bind]
  cases t
  case returned =>
    rw [Schedule.idle] at post
    cases post
    exact .inl rfl
  all_goals exact .inr rfl

theorem scheduler (done : Scheduler.execute graph proc slots grants cfg policy n mem = .ok result) :
    ∃ k, Exact (fun n => Scheduler.execute graph proc slots grants cfg policy n mem) schedulerFuel result k :=
  minimum (fun ok more => Schedule.execute_more ok more) scheduler_earlier done

def exhausted (g : Checked) := if g.procs.any Capabilities.usesSchedule then schedulerFuel else machineFuel

theorem callable (done : Scheduler.callable graph q slots policy n mem = .ok out) :
    ∃ k, Exact (fun n => Scheduler.callable graph q slots policy n mem) (exhausted graph) out k := by
  unfold Scheduler.callable at done
  cases active : graph.procs.any Capabilities.usesSchedule
  · obtain ⟨result,ok,eq⟩ := Result.bind_ok (by simpa only [active,Scheduler.Engine.run,Bool.false_eq_true,↓reduceIte] using done)
    cases eq
    obtain ⟨k,h⟩ := machine ok
    refine ⟨k,fun i => ?_⟩
    simp only [Scheduler.callable,Scheduler.Engine.run,exhausted,active,Bool.false_eq_true,↓reduceIte,h i]
    split <;> rfl
  · simp only [active,↓reduceIte,pure_bind] at done
    obtain ⟨_,permitted,done⟩ := Result.bind_ok done
    obtain ⟨_,run,eq⟩ := Result.bind_ok done
    cases eq
    obtain ⟨k,h⟩ := scheduler run
    refine ⟨k,fun i => ?_⟩
    by_cases valid : k ≤ i <;> simp [Scheduler.callable,exhausted,active,permitted,h i,valid,bind,pure,Except.bind,Except.pure]

end ViveProofs.HostEntry.Budget
