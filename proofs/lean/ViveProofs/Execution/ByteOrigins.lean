-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.ByteOrigin
import Vive.Compiler.ProofReport
import Vive.Core.Reference.Scheduler

namespace ViveProofs.Execution
open Vive Vive.Core Vive.Core.Reference Interleaving
open FrameOccupancy.Composition (Inputs)
open ByteOrigin (Plan Backing Snapshot Summary)
open OctetLifetime (store stock Outcome)
open Vive.Compiler.ProofReport (Workers)

private theorem noReplies : Hosted.Respondent graph names Hosted.closed :=
  fun _ _ _ _ _ _ _ _ _ _ reply => by cases reply

/-- The descriptor and temporary region inventory at every closed
    schedule prefix, including a task suspended inside a call. -/
theorem byteSchedule [ByteOrigin.Measure] {w : Scheduler.World} (cert : Workers g name) (plan : Plan g)
    (found : g.findProc? name = some q) (input : Inputs g.records q.decl args)
    (init : Backing g args w.memory (ByteOrigin.stride g q)) (packed : (store w.memory).Packed)
    (ran : Schedule.run g cfg policy (Execution.start q args banks) w ticks = .ok (t, v)) :
    Snapshot g q args w.memory t v.memory := by
  have run := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) ran
  cases cert with
  | ordinary cert =>
    cases Option.some.inj (cert.resolved.symm.trans found)
    exact plan.ordinary cert input init packed noReplies run
  | unwind cert =>
    cases Option.some.inj (cert.resolved.symm.trans found)
    exact plan.unwind cert input init packed noReplies run

private def frame : Workers graph name → FrameOccupancy.Composition.Certificate graph.declarations graph name true
  | .ordinary c => c.frame
  | .unwind c => c.frame

theorem bytePrefix [ByteOrigin.Measure] (cert : Workers g name) (plan : Plan g)
    (found : g.findProc? name = some q) (input : Inputs g.records q.decl args)
    (init : Backing g args m (ByteOrigin.stride g q)) (packed : (store m).Packed) (host : ByteOrigin.Replies g oracle)
    (ran : Provider.Prefix g policy oracle q args m before f ks n after) :
    ByteOrigin.Typed g f ∧ ByteOrigin.Session g (stock m) (Summary g q args) (stock m) f ks n :=
  plan.prefix (frame cert) found input init packed host ran

/-- Both dispatch paths retain the initial occupied region extents.
    An ordinary exit has reclaimed every temporary and satisfies the
    declared provenance of the descriptors in its argument frame. -/
theorem byteCallable [ByteOrigin.Measure] (cert : Workers g name) (plan : Plan g)
    (found : g.findProc? name = some q) (input : Inputs g.records q.decl args)
    (init : Backing g args m (ByteOrigin.stride g q)) (packed : (store m).Packed)
    (ran : Scheduler.callable g q args policy fuel m = .ok (stop, n)) :
    Outcome (Summary g q args) (stock m) n stop := by
  by_cases uses : g.procs.any Capabilities.usesSchedule = true
  · simp only [Scheduler.callable, uses, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at ran
    obtain ⟨_, _, call⟩ := Result.bind_ok ran
    obtain ⟨out, execute, result⟩ := Result.bind_ok call
    cases result
    obtain ⟨_, _, _, run, same⟩ := Schedule.executed execute
    have after := (byteSchedule cert plan found input init packed run).outcome
    rw [←same]
    exact after
  · simp [Scheduler.callable, uses] at ran
    exact plan.outcome (frame cert) found input init packed .closed (Provider.Execution.of_exec (host := ()) ran)

end ViveProofs.Execution
