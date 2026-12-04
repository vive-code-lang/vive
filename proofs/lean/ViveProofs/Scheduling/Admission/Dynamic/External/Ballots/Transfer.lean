-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Route
import ViveProofs.Scheduling.Admission.Dynamic.External.Original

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

variable {x : Store σ} {ts order : List Nat}

theorem extend (done : Finished e bits (order.take n) out x) : Finished e bits order out x := by
  obtain ⟨hs,bs,w,run,mem⟩ := done
  refine ⟨hs,bs,w,?_,mem⟩
  rw [←List.take_append_drop n order]
  exact run.append idle

variable (model : Model (suspendErrors e) poll) (free : Movable (suspendErrors e) poll)
include model free

/-- A completed run that used a wait in place of an error
    can have that turn removed, then be reordered into a
    shorter prefix of the given schedule. -/
theorem undo {bits : Bits} {ts : List Nat} (done : Finished (suspendErrors e) bits ts out x) : ∃ b, Finished e b ts out x := by
  obtain ⟨hs,bs,w,run,mem⟩ := done
  rcases shorten run with real | ⟨ys,lt,short⟩
  · exact ⟨bits,hs,bs,w,real,mem⟩
  have path : Finished (suspendErrors e) bits ys out x := ⟨hs,bs,w,short,mem⟩
  have len : (ts.take ys.length).length = ys.length := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  obtain ⟨b,earlier⟩ := reroute model free path (Nat.le_of_eq len.symm) x.2.1
  obtain ⟨k,answer⟩ := undo earlier
  exact ⟨k,extend answer⟩
termination_by ts.length
decreasing_by omega

omit model free

/-- All schedules with enough timestamps can realize a
    given completed result, even with several siblings
    competing for discretionary starts. -/
theorem transfer (c : Workers src p name target nominal) (fit : aligned c.proc xs)
    (service : Supplies p c.names d poll) (law : c.Permutable xs poll)
    (done : Finished (c.session d cfg policy xs m h) bits ts out x) (le : ts.length ≤ order.length) (rest : Bits) :
    ∃ b, Finished (c.session d cfg policy xs m h) b order out (x.1,rest,x.2.2) := by
  let e := c.session d cfg policy xs m h
  have model : Model (suspendErrors e) (postponed poll) := c.coupled fit service.postpone
  have free : Movable (suspendErrors e) (postponed poll) := mobility c fit service.postpone law.2 law.1
  obtain ⟨_,held⟩ := reroute model free done.postponed le rest
  exact undo model free held

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
