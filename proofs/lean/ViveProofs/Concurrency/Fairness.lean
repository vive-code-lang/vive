-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Fairness.Rank
import ViveProofs.Concurrency.Interference.Full.Calls

/-! # Estimating completion of a frame-local worker

    The reader traces one private activation through its own
    instructions, checking that each transition is independent
    of shared memory. Its returned task and number of own turns
    then bound its completion in the enclosing scheduler. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

open Runnable (boot)
open External (Needs)
open Vive.Runtime.Service (RunOptions)
open Confluence (accepts thread)
open Interference.Full (isolated)

structure Finish (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (child : Task) where
  target : Task
  terminal : phase target ≠ .live
  turns : Nat
  result : Steps p cfg policy (· = target) turns child

private theorem ended : phase (.returned stop held banks) ≠ .live := by
  cases stop <;> intro bad <;> contradiction

private theorem independent (ins : accepts (thread a) (fun _ => isolated p))
    (ran : Scheduler.active p cfg policy a w = .ok (u,v)) (steps : Steps p cfg policy post n u) :
    Steps p cfg policy post (n+1) (.active a) := by
  refine ⟨rfl,fun {i store next z} one => ?_⟩
  have local_ := isolated.free ins ran store
  cases local_.symm.trans one
  exact steps

def estimate? (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (world : World) :
    (fuel : Nat) → (child : Task) → Option (Finish p cfg policy child)
  | _, .returned stop holds banks => some ⟨.returned stop holds banks,ended,0,rfl⟩
  | k+1, .active a =>
    if ins : accepts (thread a) (fun _ => isolated p) then
      match step : Scheduler.active p cfg policy a world with
      | .error _ => none
      | .ok (u,_) => do
        let tail ← estimate? p cfg policy world k u
        return ⟨tail.target,tail.terminal,tail.turns+1,independent ins step tail.result⟩
    else none
  | _,_ => none

theorem Finish.stock {c : External.Plan p name src} (f : Finish p cfg policy child)
    (need : Needs c.method p c.root args mem (fun _ => 0)) (closed : External.closed p c.names)
    (run : Schedule.run p cfg policy (boot c.root args mem).1 (boot c.root args mem).2 ticks = .ok (t,w))
    (here : subtree path t = some child) (start : Nat) :
    ∃ elapsed ≤ f.turns * period path, ∃ last z, Schedule.run p cfg policy t w (List.range' start elapsed) = .ok (last,z) ∧
      subtree path last = some f.target := by
  obtain ⟨n,lt,_,_,_,ran,hit,rfl⟩ := deadline need closed run here f.result start
  exact ⟨n,lt,_,_,ran,hit⟩

end ViveProofs.Concurrency.Fairness
