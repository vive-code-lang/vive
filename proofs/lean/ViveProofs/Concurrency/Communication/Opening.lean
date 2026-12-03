-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Opening.Visit
import ViveProofs.Concurrency.Communication

/-! # Enabled channel schedules

    The reachability check omits a blocking receive while the
    queue is empty and the sender is open, up to the first
    protocol action. Each productive turn has a checked edge. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Opening
open Agreement.Opening
open Waiting.Network (signals cursor state)
open Authority (Ready)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Runtime.Service (RunOptions)

open Interference (Source)
open FrameOccupancy.Composition (Inputs)

def Reached (c : CheckedSet p root) (t : Task) (w : World) :=
  ∃ b, (b,state t w) ∈ c.states ∧ (b = true → clear w.protocols)

variable {p : Checked} {cfg : RunOptions} {w : World} {plan : Authority.Plan p} {id : Nat} {c : CheckedSet p root}

theorem Reached.step (io : cfg.channelIO = true) (here : Reached c t w)
    (h : Ready plan id w.protocols d q t) (valid : (Authority.model id).world w.protocols)
    (run : Scheduler.step p cfg policy i w t = .ok (u,v)) : Reached c u v := by
  by_cases no : phase t ≠ .live
  · cases t <;> try contradiction
    cases run
    exact here
  have live := Classical.not_not.mp no
  by_cases wait : Waiting.blocked cfg w.protocols t i
  · cases (Waiting.blocked_step h wait).symm.trans run
    exact here
  obtain ⟨b,hit,cl⟩ := here
  cases b
  · have some_ : ongoing t := by induction t using Vive.Compiler.Correspondence.Scheduling.forms <;> first | rfl | contradiction
    have edge := Waiting.Network.step h some_ run wait
    exact ⟨false,c.closed _ hit _ (List.mem_map.mpr ⟨_,edge,rfl⟩),fun h => by contradiction⟩
  · obtain ⟨_,edge,end_⟩ := visit io (cl rfl) h valid live (step_iff.mpr ⟨run,wait⟩)
    exact ⟨_,c.closed _ hit _ edge,end_⟩

theorem Reached.path (io : cfg.channelIO = true) (here : Reached c t w)
    (h : Ready plan id w.protocols d q t) (valid : (Authority.model id).world w.protocols)
    (run : Schedule.run p cfg policy t w ticks = .ok (u,v)) : Reached c u v := by
  induction ticks generalizing t w with
  | nil => cases run; exact here
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,one,more⟩ := Result.bind_ok run
    have next := h.step valid one
    exact ih (here.step io h valid one) next.ready next.world more

theorem connection (cert : Communication.Plan src p name) (enabled : CheckedSet p cert.scope.proc)
    (io : cfg.channelIO = true) (typed : Inputs p.records cert.scope.proc.decl args) :
    Connection (Source.entry p cfg policy cert.scope.proc args m) := by
  apply cert.connection typed
  rintro _ _ ⟨_,ran⟩
  let root := Runnable.boot cert.scope.proc args m
  have first : Reached enabled root.1 root.2 := ⟨_,enabled.start,fun h => h⟩
  obtain ⟨start,world⟩ := Authority.start cert.ready.authority cert.scope.proc cert.ready.member
    (Runnable.grants cert.scope.proc) cert.ready.fresh args m 17
  obtain ⟨_,ok,_⟩ := first.path io start world ran
  exact enabled.matches_ _ ok

end Opening

end ViveProofs.Concurrency.Communication
