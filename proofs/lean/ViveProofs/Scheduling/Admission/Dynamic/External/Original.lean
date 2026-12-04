-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Duration
import ViveProofs.Scheduling.Admission.Dynamic.External.Postponed
import ViveProofs.Scheduling.Admission.Dynamic.External.Stutter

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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}

def suspendErrors (e : Session σ) := {e with driver := deferred e.driver}

theorem Finished.postponed {e : Session σ} (r : Finished e b ts out state_) : Finished (suspendErrors e) b ts out state_ := by
  obtain ⟨_,_,_,path,mem⟩ := r
  exact ⟨_,_,_,delay_path path,mem⟩

/-- At the first possible return, no turn can be deleted
    without changing the endpoint. In particular the path
    contains no artificial wait from a postponed diagnostic. -/
theorem Exact.first {e : Session σ} (time : Exact (suspendErrors e) b n out state_) (len : ticks.length = n) :
    Finished e b ticks out state_ := by
  obtain ⟨_,_,_,path,mem⟩ := time.ready (Nat.le_of_eq len.symm)
  rcases shorten path with run | ⟨ts,lt,smaller⟩
  · exact ⟨_,_,_,run,mem⟩
  have lower := ((time ts out state_).mp ⟨_,_,_,smaller,mem⟩).1
  omega

theorem Exact.original {e : Session σ} (time : Exact (suspendErrors e) b n out state_) : Exact e b n out state_ := by
  intro ticks tag val
  constructor
  · exact fun h => (time _ _ _).mp h.postponed
  · rintro ⟨le,rfl,rfl⟩
    obtain ⟨hs,bs,w,run,mem⟩ := Exact.first time (ticks := ticks.take n) (by simp [Nat.min_eq_left le])
    refine ⟨hs,bs,w,?_,mem⟩
    rw [←List.take_append_drop n ticks]
    exact run.append idle

namespace Workers
variable (c : Workers src p name target nominal)

/-- Agreement of successful results requires commutation
    only after representing a failed poll by an indefinite
    wait. Timing of diagnostics is a separate observation. -/
def Compatible (xs : Vive.Compiler.Correspondence.Lexical.Borrowed.Actuals) (poll : Poller σ) :=
  c.Coherent xs (postponed poll)

/-- The supplier and memory admit permutations of successful
    worker steps with each launch choice following its actor. -/
def Permutable (xs : Vive.Compiler.Correspondence.Lexical.Borrowed.Actuals) (poll : Poller σ) :=
  Arranged p (postponed poll) ∧ c.Protected xs

theorem permutable (law : c.Compatible xs poll) : c.Permutable xs poll :=
  ⟨law.1,c.protected_ law.2⟩

theorem compatible (h : c.Coherent xs poll) : c.Compatible xs poll := by
  rcases c.errors h with solo|no
  · exact c.outer solo
  · rwa [Compatible,retained no]

theorem may_fail (h : c.Admissible xs) (solo : WordService.alone p) (move : Portable poll) :
    c.Compatible xs poll :=
  ⟨.inr ⟨postpones poll,move.postpone,_,solo,fun _ _ h => by cases h⟩,h⟩

/-- For a completed invocation, the first completion on all
    other orders is established in the postponed model and
    then transferred back to actual fallible polls. -/
theorem clock (fit : Vive.Compiler.Correspondence.Lexical.Borrowed.aligned c.proc xs)
    (service : Supplies p c.names d poll) (law : c.Compatible xs poll)
    (done : Finished (c.session d cfg policy xs m h) bits ticks tag_ z_) :
    ∃ n ≤ ticks.length, Exact (c.session d cfg policy xs m h) bits n tag_ z_ := by
  have held : Finished (c.session (deferred d) cfg policy xs m h) bits ticks tag_ z_ := done.postponed
  obtain ⟨n,le,time⟩ := duration (c.coordinated fit service.postpone law) (c.orders fit service.postpone law) held
  exact ⟨n,le,Exact.original time⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
