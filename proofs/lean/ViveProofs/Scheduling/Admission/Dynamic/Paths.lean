-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Tracks
import ViveProofs.Concurrency.Serial.Left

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
open Interference (Chain)

namespace Session
variable {e : Session σ} (ok : e.Model)
include ok

theorem Model.tracks : e.Tracks Projection.closed (action e.graph e.cfg e.policy) :=
  ⟨fun s l g => ok.advance s l g,fun s g => ok.actual s g⟩

/-- A scripted execution projects to any relation covering
    the selected transitions at reachable states. Only live
    turns count towards the path length. -/
theorem Model.walk {P : Nat → Prop} {R : Data → Data → Prop}
    (transfer : ∀ {i t s b v}, P i → e.Seen t s → e.advance i (data t s b) v → R (data t s b) v)
    (path_ : e.follows t s bits ticks u z rest) (allowed : ∀ i ∈ ticks, P i) (located : e.Seen t s) :
    ∃ n ≤ ticks.length, (phase u = .live → n = ticks.length) ∧
      Chain R (data t s bits) n (data u z rest) ∧ z.2 = s.2 :=
  ok.tracks.walk transfer path_ allowed located

theorem Model.left (path_ : e.path bits (List.replicate n 0) t s r) :
    ∃ k ≤ n, ordered e.graph e.cfg e.policy (e.origin bits) k (data t s r) ∧ s.2 = e.host :=
  ok.tracks.left path_

theorem Model.complete (steps : ordered e.graph e.cfg e.policy (e.origin bits) n (Serial.final answer (m,r))) :
    ∃ hs bs w, e.path bits (List.replicate n 0) (.returned answer hs bs) (w,e.host) r ∧ w.memory = m := by
  obtain ⟨t,⟨w,host⟩,_,run,eq,kept⟩ := ok.tracks.realize e.initial_seen steps
  change host = e.host at kept
  subst host
  obtain ⟨task,mem⟩ := Prod.mk.inj eq
  obtain ⟨memo,rfl⟩ := Prod.mk.inj mem
  obtain ⟨hs,bs,rfl⟩ := Confluence.job.done task
  exact ⟨hs,bs,w,run,memo⟩

end Session

end ViveProofs.Scheduling.Admission.Dynamic
