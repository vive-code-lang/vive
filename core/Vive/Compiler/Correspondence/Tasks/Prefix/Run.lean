-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Route

namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

open Scheduler (Task World Activation)
open Interleaving (noGrants)
open Interleaving.Schedule (run)

def atPC (proc : CheckedProc) (pc : Nat) (slots : Slots) (banks : Array System.Row) : Activation :=
  {frame := ⟨proc,pc,slots⟩,held := noGrants,banks}

/-- All tests pass and the caller arrives at its launch helper, or
    the first failed test leads to a refusal from the caller itself. -/
inductive Decision (proc : CheckedProc) (call : Exit) (v : Values) (banks : Array System.Row) : Bool → Task → Prop where
  | ready (reads : Knows v call.row s) : Decision proc call v banks true (.active (atPC proc call.pc s banks))
  | rejected : Decision proc call v banks false (.returned (.returned false s) noGrants banks)

private theorem before (step : Scheduler.active p cfg policy a w = .ok (t,v))
    (next : run p cfg policy t v (List.replicate n 0) = .ok (u,z)) :
    run p cfg policy (.active a) w (List.replicate (n+1) 0) = .ok (u,z) := by
  simp only [List.replicate_succ,run,Scheduler.step,Scheduler.visit,step,bind,Except.bind]
  exact next

private theorem refused (site : q.code[pc]? = some (.ret false)) :
    Scheduler.active p cfg policy (atPC q pc s banks) w = .ok (.returned (.returned false s) noGrants banks,w) := by
  simp [Scheduler.active,Scheduler.advanceFrame,Machine.advance,atPC,Interleaving.hit site,site,
    bind,Except.bind,pure,Except.pure]

private theorem tested (known : Knows v row slots) (at_ : q.code[pc]? = some (.step (.cmp .le a b) y n))
    (l : operand row a = some x) (r : operand row b = some z) :
    Scheduler.active p cfg policy (atPC q pc slots banks) w =
      .ok (.active (atPC q (if Test.holds v ⟨x,z⟩ then y else n) slots banks),w) := by
  have test : runOp policy slots w.memory (.cmp .le a b) = .ok ⟨Test.holds v ⟨x,z⟩,slots,w.memory⟩ := by
    simp [Test.holds,runOp,known.read l,known.read r,bind,Except.bind,pure,Except.pure]
  exact Partition.Compute.active (a := atPC q pc slots banks) .cmp at_ test

/-- Execute the preflight on the real scheduler. Its symbolic tests
    determine the instruction selected at completion and the run
    leaves the world intact. -/
theorem Route.result {call : Exit} (r : Route proc call pc row tests) (known : Knows values row slots) :
    ∃ n task, run p cfg policy (.active (atPC proc pc slots banks)) world (List.replicate n 0) = .ok (task,world) ∧
      Decision proc call values banks (tests.all (Test.holds values)) task := by
  induction r generalizing slots with
  | call site => exact ⟨0,_,rfl,.ready known⟩
  | @set pc row op dst term y tests no site write _ ih =>
    have step := write.compute.active (p := p) (cfg := cfg) (policy := policy) (w := world)
      (a := atPC proc pc slots banks) site (write.step known)
    obtain ⟨n,t,next,decision⟩ := ih (known.put dst (.value term))
    exact ⟨n+1,t,before step next,decision⟩
  | @check pc no row a x b z y tests site reject l rr path ih =>
    have step := tested (p := p) (cfg := cfg) (policy := policy) (banks := banks) (w := world) known site l rr
    cases h : Test.holds values ⟨x,z⟩ <;> simp only [h,List.all_cons,Bool.false_eq_true,↓reduceIte,
      Bool.false_and,Bool.true_and] at step ⊢
    · exact ⟨2,_,before step (before (refused reject) (n := 0) rfl),.rejected⟩
    · obtain ⟨n,t,after,decision⟩ := ih known
      exact ⟨n+1,t,before step after,decision⟩

end Vive.Compiler.Correspondence.Tasks.Prefix
