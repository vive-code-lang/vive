-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Session
import ViveProofs.Concurrency.Interference

namespace ViveProofs.Scheduling.Admission.Dynamic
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
open FrameOccupancy.Composition (Inputs)
open Interference (Plan)
open Confluence (accepts Known)

abbrev boot (c : Interference.Certificate raw p key) (d : Hosted.Driver σ) (cfg : RunOptions)
    (policy : RunPolicy) (xs : Slots) (m : Memory) (h : σ) := Session.boot p cfg policy c.scope.proc xs m d h

variable (c : Interference.Certificate raw p key)
variable (typed : Inputs p.records c.scope.proc.decl xs)
include c typed

theorem visits (reach : (boot c d cfg policy xs m h).Seen t s) :
    Hosted.Visits raw p c.scope.frame.names policy c.scope.proc xs t := by
  obtain ⟨_,_,run⟩ := reach
  obtain ⟨ans,_⟩ := Runnable.localProviders (driver := d) (names := c.scope.frame.names) c.closed
  exact (Hosted.prefixes (c := c.scope) typed ans run).1.visits c.scope.control

omit c typed in
private theorem accepted (plan : Plan p names) (v : Confluence.Known p names a) : supports a := by
  cases plan with
  | shared ok => exact Confluence.accepts.mono (v.accepts ok) (fun _ _ => Interference.readOnly.supported)
  | independent ok _ => exact v.accepts ok
  | partitioned ok _ _ _ => exact Confluence.accepts.mono (v.accepts ok) (fun _ _ => Interference.bounded.supported)

theorem available : ∃ t w k, (boot c d cfg policy xs m h).run ticks vote = .ok (t,w,k) := by
  obtain ⟨answers,accepts_⟩ := Runnable.localProviders (driver := d) (names := c.scope.frame.names) c.closed
  exact Runnable.Throughout.run (Runnable.ordinary c.scope c.runnable typed answers accepts_) ticks

/-- The ordinary worker certificate admits every launch stream.
    Here progress and the projected shape use only slot typing. -/
theorem monitor : (boot c d cfg policy xs m h).Model := by
  refine ⟨c.closed,?_,?_⟩
  · intro ticks b
    obtain ⟨t,w,k,run⟩ := available (d := d) (cfg := cfg) (policy := policy) (h := h) (m := m) (ticks := ticks) (vote := timed b) c typed
    exact ⟨t,(w,k),run⟩
  · intro t s seen_
    obtain ⟨clean,actives⟩ := Interference.known (visits c typed seen_)
    exact ⟨clean,fun _ mem => accepted c.plan (actives _ mem)⟩

end ViveProofs.Scheduling.Admission.Dynamic
