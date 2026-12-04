-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Isolation
import ViveProofs.Scheduling.Admission.Dynamic.Threshold

namespace ViveProofs.Scheduling.Admission.Dynamic.External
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
variable {e : Session σ} {poll : Poller σ}

theorem reply_iff {x : Store σ} : e.Replied Projection.hosted b ticks out x ↔ Finished e b ticks out x := by
  constructor
  · rintro ⟨t,⟨w,host⟩,r,go,eq,_⟩
    obtain ⟨job_,state⟩ := Prod.mk.inj eq
    obtain ⟨hs,bs,rfl⟩ := Confluence.job.done job_
    cases state
    exact ⟨hs,bs,w,go,rfl⟩
  · rintro ⟨hs,bs,w,go,mem⟩
    exact ⟨_,_,_,go,Prod.ext rfl (Prod.ext mem rfl),rfl⟩

def Exact (e : Session σ) (bits : Bits) (n : Nat) (out : Machine.Stop) (x : Store σ) :=
  ∀ ticks ans z, Finished e bits ticks ans z ↔ n ≤ ticks.length ∧ ans = out ∧ z = x

theorem Exact.ready (h : Exact e bits n out x) (le : n ≤ ticks.length) : Finished e bits ticks out x :=
  (h _ _ _).mpr ⟨le,rfl,rfl⟩

theorem duration (ok : Consistent e poll) (ready : e.ready e.start e.initial) (done : Finished e bits ticks out x) :
    ∃ n ≤ ticks.length, Exact e bits n out x := by
  obtain ⟨n,le,all⟩ := ok.timing ready (reply_iff.mpr done)
  exact ⟨n,le,fun ticks ans z => reply_iff.symm.trans (all ticks ans z)⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
