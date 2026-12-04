-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

private theorem ended (stop_ : phase t ≠ .live) : Normal e.edge (data t s bits) := by
  rintro _ ⟨_,_,h⟩
  exact stop_ ((Interference.phase_job _).symm.trans (Move.live h))

/-- Exact time, outcome, storage and stream suffix on every
    worker order for one stream of conditional grants. -/
def Exact (e : Session σ) (b : Bits) (k : Nat) (out : Machine.Stop) (m : Memory) (r : Bits) :=
  ∀ ticks ans mem rest, e.Finished b ticks ans mem rest ↔ k ≤ ticks.length ∧ ans = out ∧ mem = m ∧ rest = r

theorem Exact.complete (h : e.Exact b n out m r) (size : n ≤ ticks.length) : e.Finished b ticks out m r :=
  (h _ _ _ _).mpr ⟨size,rfl,rfl,rfl⟩

theorem Stable.timing (ok : e.Stable) (run : e.Finished b xs out m r) :
    ∃ k ≤ xs.length, e.Exact b k out m r := by
  obtain ⟨_,_,_,done,rfl⟩ := run
  obtain ⟨n,le,_,first_,_⟩ := ok.toModel.history done
  refine ⟨n,le,fun ticks ans mem rest => ?_⟩
  constructor
  · rintro ⟨_,_,_,other,rfl⟩
    obtain ⟨_,paid,_,then_,_⟩ := ok.toModel.history other
    obtain ⟨_,count,more⟩ := first_.remaining ok.diamond Session.final then_
    obtain ⟨none,eq⟩ := more.terminal Session.final
    obtain ⟨same,vals⟩ := Prod.mk.inj eq
    obtain ⟨m1,m2⟩ := Prod.mk.inj vals
    exact ⟨by omega,Confluence.Job.done.inj same,m1,m2⟩
  · rintro ⟨enough,rfl,rfl,rfl⟩
    obtain ⟨u,⟨w,h⟩,q,run_⟩ := ok.available.script ticks b
    obtain ⟨_,_,size,then_,keep⟩ := ok.toModel.history run_
    obtain ⟨k,count,more⟩ := first_.remaining ok.diamond Session.final then_
    have zero : k = 0 := by
      by_cases live : phase u = .live
      · have := size live
        omega
      · exact (more.terminal (ended live)).1
    rw [zero] at more
    obtain ⟨same,vals⟩ := Prod.mk.inj more.zero
    obtain ⟨memo,tail⟩ := Prod.mk.inj vals
    change h = e.host at keep
    subst h
    obtain ⟨hs,bs,rfl⟩ := Confluence.job.done same
    exact ⟨hs,bs,w,tail ▸ run_,memo⟩

end Session

end ViveProofs.Scheduling.Admission.Dynamic
