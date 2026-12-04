-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Arrival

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
namespace Session
variable {e : Session σ} {v : Projection σ κ ρ} {op : Projection.Operation κ}

def Replied (e : Session σ) (v : Projection σ κ ρ) (bits : Bits) (ticks : List Nat)
    (out : Machine.Stop) (x : Memory × κ) :=
  ∃ t s rest, e.path bits ticks t s rest ∧ v.data t s rest = Serial.final out x ∧ v.retained s.2 = v.retained e.host

private theorem Consistent.longer (ok : e.Consistent v op) (all : e.AllOrders)
    (first_ : Chain (e.reduction v op) (v.data e.start e.initial b) n (Serial.final out x))
    (enough : n ≤ ticks.length) : e.Replied v b ticks out x := by
  let pre := ticks.take n
  have size : pre.length = n := by simp [pre,Nat.min_eq_left enough]
  have steps : Chain (e.reduction v op) (v.data e.start e.initial b) pre.length (Serial.final out x) := by rwa [size]
  obtain ⟨u,z,q,run_,eq⟩ := ok.arrive (dest := Serial.final out x) all True.intro pre steps e.initial_seen
  obtain ⟨_,_,_,_,keep⟩ := ok.toTracks.history run_
  obtain ⟨_,_,rfl⟩ := Confluence.job.done (Prod.mk.inj eq).1
  have longer := run_.append (idle (ticks := ticks.drop n))
  rw [show pre ++ ticks.drop n = ticks from List.take_append_drop ..] at longer
  exact ⟨_,z,q,longer,eq,keep⟩

/-- A successful run needs the same number of turns on every
    order. The proof counts each deferred response as a turn. -/
theorem Consistent.time (ok : e.Consistent v op) (all : e.AllOrders)
    (run : e.Replied v b xs out final_) :
    ∃ n ≤ xs.length, ∀ ticks response y, e.Replied v b ticks response y ↔ n ≤ ticks.length ∧ response = out ∧ y = final_ := by
  obtain ⟨_,_,_,done,same,_⟩ := run
  obtain ⟨n,le,_,first_,_⟩ := ok.toTracks.history done
  rw [same] at first_
  refine ⟨n,le,fun ticks ans y => ?_⟩
  constructor
  · rintro ⟨_,_,_,other,eq_,_⟩
    obtain ⟨_,paid,_,then_,_⟩ := ok.toTracks.history other
    rw [eq_] at then_
    obtain ⟨_,count,more⟩ := first_.remaining ok.diamond completed then_
    obtain ⟨none,eq⟩ := more.terminal completed
    obtain ⟨same,vals⟩ := Prod.mk.inj eq
    exact ⟨by omega,Confluence.Job.done.inj same,vals⟩
  · rintro ⟨enough,rfl,rfl⟩
    exact ok.longer all first_ enough

theorem Consistent.timing (ok : e.Consistent v op) (ready_ : e.ready e.start e.initial)
    (run : e.Replied v b xs out final_) :
    ∃ n ≤ xs.length, ∀ ticks response y, e.Replied v b ticks response y ↔ n ≤ ticks.length ∧ response = out ∧ y = final_ :=
  ok.time (allOrders ready_) run

end Session

end ViveProofs.Scheduling.Admission.Dynamic
