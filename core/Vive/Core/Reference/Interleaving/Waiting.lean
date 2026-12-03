-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Bound
import Vive.Core.Reference.Interleaving.Waiting.Protocol
import Vive.Core.Reference.Interleaving.Waiting.Tree
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! For an initialized worker graph, classify every reached state with
    the actual selector. Internal waits cover the behavior of the service
    primitives under a fixed configuration. A hosted provider's response
    depends separately on its environment. -/
namespace Vive.Core.Reference.Interleaving.Waiting

open Runnable (boot Throughout)
open Scheduler (World Task)

variable {p : Checked} {driver : Hosted.Driver σ} {host : σ} {w : World}

theorem nonblocking_after (ok : Runnable.Certificate src p q names) (clean : p.procs.all nonblocking)
    (ran : Hosted.run driver p cfg policy (boot q args mem).1 ((boot q args mem).2,host) ticks admit = .ok (t,w,after)) :
    ∀ next, ¬ blocked cfg w.protocols t next := by
  obtain ⟨ready,_⟩ := Authority.after_hosted ok.authority ok.member ok.fresh mem args 17 ran
  exact fun _ => never clean ready

private theorem remains (available : Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (ran : Schedule.run p cfg policy t w ticks = .ok (u,v)) :
    Throughout p cfg policy Hosted.closed u v () (fun _ _ => true) := by
  induction ticks generalizing t w with
  | nil => cases ran; exact available
  | cons tick rest ih =>
    obtain ⟨u,v,step,go⟩ := available.next tick
    rw [Schedule.run,step] at ran
    exact ih go ran

def Within (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (t : Task) (w : World) (start : Nat) :=
  ∃ k, k < 2^depth t ∧ Schedule.run p cfg policy t w (List.range' start k) = .ok (t,w) ∧
    blocked cfg w.protocols t (start+k) = false ∧ ∃ u v, Scheduler.step p cfg policy (start+k) w t = .ok (u,v)

/-- A single traversal distinguishes a permanent internal deadlock from
    a nonwaiting turn reachable within the selector's period. Ordinary
    back edges and already returned tasks may revisit their current state. -/
theorem classify (ok : Runnable.Certificate src p q names)
    (available : Runnable.Progress p cfg policy q args mem Hosted.closed () (fun _ _ => true))
    (ran : Schedule.run p cfg policy (boot q args mem).1 (boot q args mem).2 ticks = .ok (t,w)) :
    if stalled cfg w.protocols t then
      Deadlocked cfg w.protocols t ∧ ∀ more, Schedule.run p cfg policy t w more = .ok (t,w)
    else ∀ start, Within p cfg policy t w start := by
  obtain ⟨ready,_⟩ := Authority.after_schedule ok.authority ok.member ok.fresh mem args 17 ran
  split
  · rename_i yes
    have stuck := (stalled_iff _).mp yes
    exact ⟨stuck,stuck.run ready⟩
  · rename_i no
    exact enabled_within ready (remains available ran) fun stuck => no ((stalled_iff _).mpr stuck)

end Vive.Core.Reference.Interleaving.Waiting
