-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Rejected
import ViveProofs.Scheduling.Admission.Dynamic.External.Failure
import ViveProofs.Scheduling.Admission.Dynamic.External.Reporting

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep.Intent (seeks)

def reporting (poll : Poller σ) (msg : String) : Watch σ :=
  ⟨fun _ => False,fun leaf args x => Reports (poll leaf args x.1) x.2.2 msg⟩

theorem reporting_eq : reporting poll msg = during poll (watch (rejected poll msg)) := by
  unfold reporting during
  congr 1
  funext leaf args x
  exact propext reports_iff

/-- The source reaches a supplier invocation that waits finitely
    often and then gives this diagnostic. -/
def Diagnostic (src : Lexical.Borrowed.Program) (pol : RunPolicy) (poll : Poller σ) (name : String)
    (xs : Actuals) (x : Store σ) (msg : String) :=
  seeks (source src pol (settled poll)) (reporting poll msg).intent name xs x

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : independent p) (fit : aligned c.proc xs)

include c ok service law fit

/-- With admission decisions fixed, every worker order fails
    with the same diagnostic on the same turn. -/
theorem error_time {x : Store σ} : Diagnostic src pol poll name xs x msg ↔
    ∃ n, ∀ ticks : List Nat, ticks.length = n → ∀ i, FailsAt (c.session d cfg pol xs x.1 x.2.2) x.2.1 ticks i msg := by
  rw [Diagnostic,reporting_eq,c.positions (cfg := cfg) ok service law fit]
  simp only [c.fails fit service (independent.outside law)]
  constructor
  · rintro ⟨n,go⟩
    exact ⟨n,fun t time _ => go t time⟩
  · rintro ⟨n,go⟩
    exact ⟨n,fun t time => go t time 0⟩

theorem error_iff {x : Store σ} : Diagnostic src pol poll name xs x msg ↔
    ∃ ticks i, FailsAt (c.session d cfg pol xs x.1 x.2.2) x.2.1 ticks i msg := by
  rw [Diagnostic,reporting_eq,c.probe_iff (cfg := cfg) ok service law fit]
  simp only [c.fails fit service (independent.outside law),exists_const]

omit ok in
theorem fails_voted : Fails (c.session d cfg pol xs m h) msg ↔ Occurred (c.session d cfg pol xs m h) (rejected poll msg) := by
  let e := c.session d cfg pol xs m h
  constructor
  · rintro ⟨ticks,vote,err⟩
    obtain ⟨pre,i,_,t,⟨w,host⟩,_,run,err⟩ := run_failed.mp err
    have past : e.Seen t (w,host) := ⟨pre,vote,run⟩
    have step : e.step i (w,host) t (record i t (vote i) (fun _ => true)) = .error msg := recorded.trans err
    obtain ⟨a,rfl,q,hit⟩ := c.rejected_at fit service (independent.outside law) past step
    exact ⟨pre,vote,_,w,host,i,a,run,rfl,q,hit⟩
  · rintro ⟨ticks,vote,t,w,host,i,a,run,picked,q,hit⟩
    have past : e.Seen t (w,host) := ⟨ticks,vote,run⟩
    have solo := outside.root (independent.outside law) (c.visits fit service.replies past) picked q
    subst t
    have step : e.step i (w,host) (.active a) (record i (.active a) (vote i) (fun _ => true)) = .error msg :=
      (submitted_error q service.linked).mpr hit
    exact ⟨ticks ++ [i],vote,run_failed.mpr ⟨ticks,i,[],_,_,rfl,run,recorded.symm.trans step⟩⟩

theorem diagnostics :
    (∃ b, Diagnostic src pol poll name xs (m,b,h) msg) ↔ Fails (c.session d cfg pol xs m h) msg := by
  rw [c.fails_voted service law fit,←c.issued ok service law fit]
  simp only [Diagnostic,reporting_eq]

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
