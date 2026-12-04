-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Timing
import ViveProofs.Scheduling.Admission.Dynamic.Left

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open ViveProofs.Concurrency
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet emitted resultWidth Verifier)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Program Actuals aligned returned callArgs)
open Interleaving
variable {p : Checked} {d : Hosted.Driver σ}

namespace Workers
variable (c : Workers src p name target nominal)

def memory (xs : Actuals) (m : Memory) := c.parallel.plan.input c.parallel.scope.proc (c.args xs) m

def unrestricted := c.parallel.plan.unrestricted c.parallel.scope.proc

theorem any_memory (h : c.unrestricted) : c.memory xs m := Interference.Plan.any_memory h

def assumptions (xs : Actuals) (m : Memory) := c.valid xs ∧ c.memory xs m

theorem stable (inputs : aligned c.proc xs) (apart : c.memory xs m) (one : single p) :
    (c.engine d cfg policy h xs m).Stable := by
  rw [←boot_eq]
  exact Dynamic.stable c.parallel ⟨c.typed inputs,apart⟩ one

variable (valid : c.assumptions xs m) (one : single p)
include valid one

/-- One launch stream gives the same output slots, memory and
    residual stream at the same sharp threshold on every order.
    Such a threshold exists exactly for the finite lexical results. -/
theorem exact_iff :
    (source src policy).produces name xs (m,b) v (n,r) ↔
      aligned c.proc xs ∧ ∃ k slots, (c.engine d cfg policy h xs m).Exact b k (.returned v.isSome slots) n r ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  rw [c.left_iff (d := d) (cfg := cfg) (h := h) valid.1]
  constructor
  · rintro ⟨fit,_,slots,done,outputs⟩
    obtain ⟨k,_,time⟩ := (c.stable fit valid.2 one).timing done
    exact ⟨fit,k,slots,time,outputs⟩
  · rintro ⟨fit,k,slots,time,outputs⟩
    exact ⟨fit,k,slots,time.complete (by simp),outputs⟩

theorem observed (fit : aligned c.proc xs) (done : c.Done d cfg policy h xs m b v n r ticks) :
    (source src policy).produces name xs (m,b) v (n,r) := by
  obtain ⟨slots,steps,output⟩ := done
  obtain ⟨k,_,time⟩ := (c.stable fit valid.2 one).timing steps
  exact (c.exact_iff valid one).mpr ⟨fit,k,slots,time,output⟩

theorem run_iff :
    (source src policy).produces name xs (m,b) v (n,r) ↔
      aligned c.proc xs ∧ ∃ ticks, c.Done d cfg policy h xs m b v n r ticks := by
  constructor
  · intro src_
    obtain ⟨fit,_,s⟩ := (c.left_iff (d := d) (cfg := cfg) (h := h) valid.1).mp src_
    exact ⟨fit,_,s⟩
  · rintro ⟨fit,_,s⟩
    exact c.observed valid one fit s

/-- Possible results for all stream choices are exactly the
    actual results over all voters and all worker schedules. -/
theorem outcomes :
    (∃ b r, (source src policy).produces name xs (m,b) v (n,r)) ↔
      ∃ vote, Runs p c.proc policy d cfg h vote xs m v n := by
  constructor
  · rintro ⟨_,_,src_⟩
    exact c.realized valid.1 src_
  · rintro ⟨vote,fit,ticks,slots,hs,bs,w,run,mem,fields⟩
    obtain ⟨b,steps⟩ := scripted run (fun _ => true)
    exact ⟨b,_,c.observed valid one fit (d := d) ⟨slots,⟨hs,bs,w,steps,mem⟩,fields⟩⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic
