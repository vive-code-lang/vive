-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Reports
import ViveProofs.Scheduling.Admission.Dynamic.History.Transfer
import ViveProofs.Scheduling.Admission.Dynamic.Completion

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Lexical (Packet resolveFiles resolveText emitted resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned returned)
open ViveProofs.Expressions
open Interleaving
variable {α : Type} [Origin α] {src : Result α} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Tasks.History (Stamp Recorded hosted_log)
open Scheduler (Task Activation World)


/-- Exact chronological launch sequence in a source resolved
    from its text or associated manifest declarations. -/
def Capture (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals)
    (m : Memory) (log : Record) (v : Option Packet) (n : Memory) :=
  ∃ f, src = .ok f ∧ Issued (Origin.program f) name policy xs m log v n

def Supplied (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals)
    (m : Memory) (bits : List Bool) (v : Option Packet) (n : Memory) :=
  ∃ log, bits = votes log ∧ Capture src name policy xs m log v n

theorem supplies_iff :
    Supplied src name policy xs m values v n ↔ Produced src name policy xs m (pack values marker) v n marker := by
  constructor
  · rintro ⟨log,eq,_,f,h⟩
    exact ⟨_,f,marked_iff.mpr ⟨log,eq,h⟩⟩
  · rintro ⟨_,f,run⟩
    obtain ⟨log,eq,h⟩ := marked_iff.mp run
    exact ⟨log,eq,_,f,h⟩

variable (c : Certificate src compiled name target nominal) (ok : c.assumptions xs m)
include c ok

/-- Every terminal raw frame explains a complete history of
    named lexical requests and the corresponding actual visits,
    even when the same source token appears repeatedly. -/
theorem explained (fit : aligned c.proc xs)
    (run : RecordedAt d c.graph cfg policy vote (c.engine d cfg policy h xs m).start
      (c.engine d cfg policy h xs m).initial ticks marks (.returned stop_ held banks) (w,z)) :
    ∃ log v slots, Capture src name policy xs m log v w.memory ∧ Aligned policy (events vote ticks marks) log ∧
      z = h ∧ stop_ = .returned v.isSome slots ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  let e := c.engine d cfg policy h xs m
  have script := recorded_script run marker
  obtain ⟨_,_,_,_,kept⟩ := (c.workers.model (d := d) (cfg := cfg) (h := h) fit).history script
  change z = h at kept
  subst z
  have finish : e.Finished (pack (proposals vote ticks marks) marker) ticks stop_ w.memory marker := ⟨_,_,_,script,rfl⟩
  obtain ⟨v,slots,src_,out⟩ := c.completed fit ok finish
  obtain ⟨log,eq,known⟩ := supplies_iff.mpr src_
  exact ⟨log,v,slots,known,⟨eq,granted c.workers.parallel.closed run⟩,rfl,out⟩

/-- For a known lexical history, any sufficiently long schedule
    with distinct timestamps realizes its exact proposed grants.
    The threshold is necessary on every schedule, including
    repeated timestamps, for a run consulting those votes. -/
theorem realizes (src_ : Capture src name policy xs m log v n) :
    ∃ k slots, aligned c.proc xs ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots ∧
      (∀ ticks ans mem, Observed (c.engine d cfg policy h xs m) ticks (votes log) ans mem →
        k ≤ ticks.length ∧ ans = .returned v.isSome slots ∧ mem = n) ∧
      (∀ ticks : List Nat, ticks.Nodup → k ≤ ticks.length →
        Observed (c.engine d cfg policy h xs m) ticks (votes log) (.returned v.isSome slots) n) := by
  obtain ⟨fit,k,slots,time,vals,loans⟩ := (c.exact_iff (d := d) (cfg := cfg) (h := h) ok).mp (supplies_iff.mp ⟨log,rfl,src_⟩)
  refine ⟨k,slots,fit,vals,loans,?_,fun _ fresh enough => (observed_iff fresh).mpr (time.complete enough)⟩
  intro _ _ _ found
  obtain ⟨len,s,final,_⟩ := (time _ _ _ _).mp (found.finished marker)
  exact ⟨len,s,final⟩

end ViveProofs.Scheduling.Admission.Dynamic.History
