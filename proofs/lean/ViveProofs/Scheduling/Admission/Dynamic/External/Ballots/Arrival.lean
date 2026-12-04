-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Route
import ViveProofs.Scheduling.Admission.Dynamic.External.Issued

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}
open Interference.Choices (Free PairState possible step Route)

open Interference.Choices (Retain)
variable {Q : Point σ → Prop}

private theorem switch (one : Move f i t m u n) (single_ : Checkpoint.single u) : Move f j t m u n := by
  cases one with
  | act go => exact .act go
  | collect => exact .collect
  | left | right => contradiction

theorem singleton (single_ : Checkpoint.single x.1) : Retain op P (· = x) := by
  rintro _ _ _ ⟨i,b,go⟩ rfl j
  exact ⟨b,_,switch go single_,rfl⟩

def Live (e : Session σ) (ts : List Nat) := ∃ b t s r, e.path b ts t s r ∧ phase t = .live

variable (model : Model e poll) (free : Movable e poll)
include model free

theorem aim (rule : Retain (family e poll) (Located e) Q) (hit : Q (view t s))
    (run : e.path bits ts t s r) (live : phase t = .live) (eq : ys.length = ts.length) :
    ∃ b u z, e.path b ys u z r ∧ Q (view u z) := by
  obtain ⟨n,_,len,chain⟩ := walk model run e.initial_seen
  rw [len live,←eq] at chain
  obtain ⟨x,path,ok⟩ := free.arrive rule ⟨_,_,e.initial_seen,rfl⟩ chain hit
  obtain ⟨b,u,z,go,rfl⟩ := realize model e.initial_seen path r
  exact ⟨b,u,z,go,ok⟩

/-- A live prefix of length k is possible on any selector
    order of length k, with a suitable launch stream. -/
theorem living (h : Live e ts) (eq : ys.length = ts.length) : Live e ys := by
  obtain ⟨b,t,s,r,path,live⟩ := h
  obtain ⟨_,u,_,q,on⟩ := aim model free free.live ((Interference.phase_job t).trans live) path live eq
  exact ⟨_,u,_,r,q,(Interference.phase_job u).symm.trans on⟩

/-- Recover a singleton actor at the same instant, including
    its stack, memory, host and remaining proposals. -/
theorem actor (seen_ : At e bits ts f ks x) (len : ys.length = ts.length) : ∃ b, At e b ys f ks x := by
  obtain ⟨a,w,path,rfl,rfl,mem⟩ := seen_
  have rule : Retain (family e poll) (Located e) (· = view (.active a) (w,x.2.2)) := singleton (x := view (.active a) (w,x.2.2)) trivial
  obtain ⟨b,u,z,go,same⟩ := aim model free rule rfl path rfl len
  refine ⟨b,from_snapshot go ?_⟩
  obtain ⟨fst,memory,host⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj same)
  exact Prod.ext fst (Prod.ext (memory.trans mem) (Prod.ext rfl host))

theorem probe (seen_ : Probes e test b ts) (len : ys.length = ts.length) : ∃ r, Probes e test r ys := by
  obtain ⟨f,ks,x,at_,q⟩ := seen_
  obtain ⟨_,loc⟩ := actor model free at_ len
  exact ⟨_,f,ks,x,loc,q⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
