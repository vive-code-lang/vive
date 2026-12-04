-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Quiet
import ViveProofs.Scheduling.Admission.Dynamic.External.Progress
import ViveProofs.Scheduling.Admission.Dynamic.External.Assignment
import ViveProofs.Scheduling.Admission.Dynamic.Consistent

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
open Interference (Independent)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
variable {poll : Poller σ}

abbrev Consistent (e : Session σ) (poll : Poller σ) := e.Consistent Projection.hosted (act e poll)

namespace Workers
variable (c : Workers src p name target nominal)

/-- Disjoint writes, a single concurrent consumer of the
    launch stream and native requests owned by the parent. -/
structure Isolation where
  solo : outside p
  one : single p
  plan : Interference.Plan p c.names (parallelBytes p)

def isolation : Result c.Isolation := do
  if h : outside p then
    if one : single p then return ⟨h,one,← Interference.plan? c.scope (parallelBytes p)⟩
    throw "both children can consume launch decisions"
  throw "a concurrent child can reach a native supplier"

def Separated (xs : Actuals) := ∃ i : c.Isolation, i.plan.input c.scope.proc (c.args xs) {}

def unrestricted := c.isolation.toOption.any (·.plan.unrestricted c.scope.proc)

theorem any_input (h : c.unrestricted) : c.Separated xs := by
  cases case_ : c.isolation <;> simp only [unrestricted,case_,Except.toOption,Option.any] at h
  · contradiction
  exact ⟨_,Interference.Plan.any_memory h⟩

theorem solo (law : c.Separated xs) : outside p := law.choose.solo

variable (fit : aligned c.proc xs) (service : Supplies p c.names d poll) (law : c.Separated xs)
include c fit service law

private theorem base (seen_ : (c.session d cfg policy xs m host).Seen t s) :
    Independent (Interference.advance p cfg policy) s.1.memory (job t) := by
  have known := c.visits fit service.replies seen_
  have act := (Interference.known known).2
  obtain ⟨⟨own,_,plan⟩,input⟩ := law
  cases plan with
  | shared all =>
    apply Interference.pairs
    exact fun l r _ => Interference.Commute.reads
      ((act _ (Interference.present l)).accepts all) ((act _ (Interference.present r)).accepts all)
  | independent _ jobs =>
    exact Interference.gates.independent jobs known (fun h => by cases h)
  | partitioned all jobs grants plan =>
    have tree := c.assigned fit service own all grants plan input seen_
    exact Interference.gates.independent jobs known fun _ => tree.compatible fun a v => Hosted.has_rights grants (act a v).1

theorem consistent : Consistent (c.session d cfg policy xs m h) poll where
  toTracks := c.coupled fit service
  clean := by rintro _ ⟨_,_,_,seen_,rfl⟩; exact (c.safe fit service.replies seen_).1
  independent := by
    rintro _ ⟨_,_,_,seen_,rfl⟩
    have known := c.visits fit service.replies seen_
    have basic := c.base fit service law seen_
    exact stable (c.solo law) known (Dynamic.independent law.choose.one known basic)

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
