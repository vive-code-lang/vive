-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Certificate
import ViveProofs.Scheduling.Admission.Dynamic.History.Unique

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


def evaluate (src : Result α) (name : String) (policy : RunPolicy) (xs : Actuals) (m : Memory)
    (proposed : List Bool) (fuel : Nat) :=
  src.toOption.bind fun f => (model (Origin.program f) policy sequence).evaluate fuel name xs (m,proposed)

/-- The list must have one bit per actual lexical request.
    Its length can depend on the previous choices. -/
theorem evaluated_iff :
    (∃ fuel trace, evaluate src name policy xs m proposed fuel = some (trace,v,n,[])) ↔
      Supplied src name policy xs m proposed v n := by
  cases src with
  | error msg => simp [evaluate,Supplied,Capture,Except.toOption]
  | ok front =>
    simp only [evaluate,Except.toOption,Option.bind,Supplied,Capture,Except.ok.injEq,exists_eq_left']
    rw [←Vive.Compiler.Correspondence.Lexical.Borrowed.Program.evaluate_iff,model_iff,runs_iff]
    simp only [sequence_iff,List.append_nil]

theorem Capture.unique (left : Capture src name pol xs m log v n) (right : Capture src name pol xs m other w s)
    (seq : votes log = votes other) : log = other ∧ v = w ∧ n = s := by
  obtain ⟨_,rfl,l⟩ := left
  obtain ⟨_,r,r'⟩ := right
  cases r
  exact l.unique r' seq

variable (c : Certificate src compiled name target nominal) (ok : c.assumptions xs m)
include ok

theorem actual (fit : aligned c.proc xs) (run : (c.engine d cfg policy h xs m).run ticks vote = .ok (.returned stop_ held banks,w,z)) :
    ∃ marks log v slots, RecordedAt d c.graph cfg policy vote (c.engine d cfg policy h xs m).start
      (c.engine d cfg policy h xs m).initial ticks marks (.returned stop_ held banks) (w,z) ∧
      Capture src name policy xs m log v w.memory ∧ Aligned policy (events vote ticks marks) log ∧
      z = h ∧ stop_ = .returned v.isSome slots ∧ emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  obtain ⟨marks,log⟩ := hosted_log run
  obtain ⟨hist,v,s,rest⟩ := explained c ok fit log
  exact ⟨marks,hist,v,s,log,rest⟩

/-- The exact recorded choice list suffices for the lexical
    evaluator to reproduce the hosted result and post-memory. -/
theorem reports_iff :
    Supplied src name policy xs m choices v n ↔
      aligned c.proc xs ∧ ∃ ticks slots, Observed (c.engine d cfg policy h xs m) ticks choices (.returned v.isSome slots) n ∧
        emitted xs.length (resultWidth c.proc) v slots ∧ returned xs slots := by
  constructor
  · rintro ⟨log,rfl,src_⟩
    obtain ⟨k,slots,fit,out,views,_,run⟩ := realizes (d := d) (cfg := cfg) (h := h) c ok src_
    exact ⟨fit,List.range k,slots,run _ List.nodup_range (by simp),out,views⟩
  · rintro ⟨fit,ts,slots,seen_,outputs⟩
    apply supplies_iff.mpr
    exact c.produced.mpr (c.workers.observed ok c.one fit ⟨slots,seen_.finished marker,outputs⟩)

end ViveProofs.Scheduling.Admission.Dynamic.History
