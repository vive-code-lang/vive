-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Threshold
import ViveProofs.Scheduling.Admission.Dynamic.Diamond
import ViveProofs.Scheduling.Admission.Dynamic.Workers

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
open Interference (Chain Normal)
open Serial (final)

namespace Session
variable {e : Session σ}

private theorem matched : e.Replied Projection.closed b ticks out (m,r) ↔ e.Finished b ticks out m r := by
  constructor
  · rintro ⟨t,⟨w,h⟩,b,run,eq,keep⟩
    change h = e.host at keep
    subst h
    obtain ⟨job_,val⟩ := Prod.mk.inj eq
    obtain ⟨hs,bs,rfl⟩ := Confluence.job.done job_
    obtain ⟨memo,rfl⟩ := Prod.mk.inj val
    exact ⟨hs,bs,w,run,memo⟩
  · rintro ⟨hs,bs,w,go,rfl⟩
    exact ⟨_,_,_,go,rfl,rfl⟩

/-- Exact time, outcome, storage and stream suffix on every
    worker order for one stream of conditional grants. -/
def Exact (e : Session σ) (b : Bits) (k : Nat) (out : Machine.Stop) (m : Memory) (r : Bits) :=
  ∀ ticks ans mem rest, e.Finished b ticks ans mem rest ↔ k ≤ ticks.length ∧ ans = out ∧ mem = m ∧ rest = r

theorem Exact.complete (h : e.Exact b n out m r) (size : n ≤ ticks.length) : e.Finished b ticks out m r :=
  (h _ _ _ _).mpr ⟨size,rfl,rfl,rfl⟩

theorem Stable.timing (ok : e.Stable) (run : e.Finished b xs out m r) :
    ∃ k ≤ xs.length, e.Exact b k out m r := by
  obtain ⟨n,le,full⟩ := ok.consistent.timing ok.available (matched.mpr run)
  refine ⟨n,le,fun ts ans mem rest => ?_⟩
  simpa only [matched,Prod.mk.injEq] using full ts ans (mem,rest)

end Session

end ViveProofs.Scheduling.Admission.Dynamic
