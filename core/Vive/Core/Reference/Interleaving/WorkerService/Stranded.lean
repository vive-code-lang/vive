-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.WorkerService.Entry
import Vive.Core.Reference.Interleaving.Waiting.Network.Completion
import Vive.Core.Reference.Interleaving.Authority.Service

/-! # A concrete stranded worker tree

    Verify a stock prefix on typed arguments. From the reached
    tree every next priority selects an internal wait. Every
    stock budget produces the interpreter's fuel diagnostic.
    The service probe uses the service entry and its initial
    literal regions; callers can supply other typed inputs. -/
namespace Vive.Core.Reference.Interleaving.WorkerService
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Runnable (boot)

structure Stranded (p : Checked) (name : String) where
  worker : Entry p name
  args : Slots
  typed : FrameOccupancy.Composition.Inputs p.records worker.root.decl args
  memory : Memory
  cfg : RunOptions
  policy : RunPolicy
  turns : Nat
  task : Task
  world : World
  prefix_ : Schedule.run p cfg policy (boot worker.root args memory).1 (boot worker.root args memory).2 (List.range turns) =
    .ok (task,world)
  frozen : Waiting.Deadlocked cfg world.protocols task

theorem Stranded.fixed {policy : RunPolicy} (c : Stranded p name) (ticks : List Nat) :
    Schedule.run p c.cfg policy c.task c.world ticks = .ok (c.task,c.world) := by
  obtain ⟨r⟩ := c.worker.runnable
  obtain ⟨h,_⟩ := Authority.after_schedule r.authority r.member r.fresh c.memory c.args 17 c.prefix_
  exact c.frozen.run h ticks

theorem Stranded.extends (c : Stranded p name) (ticks : List Nat) :
    Schedule.run p c.cfg c.policy (Runnable.boot c.worker.root c.args c.memory).1 (Runnable.boot c.worker.root c.args c.memory).2 (List.range c.turns ++ ticks) = .ok (c.task,c.world) := by
  rw [Schedule.run_append,c.prefix_]
  exact c.fixed ticks

private theorem no_result (ok : Waiting.Deadlocked cfg w.protocols t)
    (tail : Schedule.run p cfg policy u z xs = .ok (t,w)) : ongoing u := by
  cases u <;> try rfl
  rw [Schedule.idle] at tail
  cases tail
  exact (ok.unfinished _ _ _ rfl).elim

private theorem finish (h : ongoing t) : Schedule.finish fuel (t,w) = .error s!"execution has not returned after {fuel} steps" := by
  cases t <;> first | contradiction | rfl

theorem Stranded.exhausted (c : Stranded p name) (fuel : Nat) :
    Scheduler.execute p c.worker.root c.args (Runnable.grants c.worker.root) c.cfg c.policy fuel c.memory =
      .error s!"execution has not returned after {fuel} steps" := by
  rw [Schedule.execute_eq]
  change (Schedule.run p c.cfg c.policy (Runnable.boot c.worker.root c.args c.memory).1 (Runnable.boot c.worker.root c.args c.memory).2 (List.range fuel) >>= Schedule.finish fuel) = _
  rcases Nat.le_total c.turns fuel with enough | less
  · have split_ : fuel = c.turns + (fuel-c.turns) := by omega
    rw [split_,List.range_add,c.extends]
    exact finish (no_result c.frozen (c.fixed (policy := c.policy) []))
  · have split_ : c.turns = fuel + (c.turns-fuel) := by omega
    have past := c.prefix_
    rw [split_,List.range_add,Schedule.run_append] at past
    obtain ⟨⟨t,w⟩,start,rest⟩ := Result.bind_ok past
    rw [start]
    exact finish (no_result c.frozen rest)

def exhibit (worker : Entry p name) (args : Slots) (typed : FrameOccupancy.Composition.Inputs p.records worker.root.decl args)
    (memory : Memory) (cfg : RunOptions) (policy : RunPolicy) (turns : Nat) : Result (Stranded p name) := do
  let first := boot worker.root args memory
  let ⟨⟨t,w⟩,run,dead⟩ ← Waiting.exhibit p cfg policy first.1 first.2 (List.range turns)
  return ⟨worker,args,typed,memory,cfg,policy,turns,t,w,run,dead⟩

private def offset (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (fuel i : Nat) (t : Task) (w : World) : Option Nat := do
  guard (ongoing t)
  if Waiting.stalled cfg w.protocols t then return i
  match fuel with
  | 0 => none
  | k+1 =>
    let (u,z) ← (Scheduler.step p cfg policy i w t).toOption
    offset p cfg policy k (i+1) u z

/-- Use the stock budget of Compiler.Service.run for the witness search. -/
def strand? (worker : Entry p name) (fuel := 100000) : Option (Stranded p name) :=
  if main : name = "main" then
    match entered : Vive.Compiler.Service.entry p with
    | .error _ => none
    | .ok (q,_) => do
      have same : q = worker.root := Option.some.inj ((Authority.entry_spec entered).root.symm.trans (main ▸ worker.resolved))
      let args := Array.replicate worker.root.decl.args.length none
      have typed : FrameOccupancy.Composition.Inputs p.records worker.root.decl args := by
        have v := (Waiting.Network.entry_inputs entered).2
        rwa [same] at v
      let m : Memory := {regions := p.byteData.map ByteArray.mk}
      let first := boot worker.root args m
      let turns ← offset p {} {} fuel 0 first.1 first.2
      (exhibit worker args typed m {} {} turns).toOption
  else none

end Vive.Core.Reference.Interleaving.WorkerService
