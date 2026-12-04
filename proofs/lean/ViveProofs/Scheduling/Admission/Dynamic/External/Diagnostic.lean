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

private theorem NoErrors.excluded (no : NoErrors poll) (bad : Reports (poll name args m) h msg) : False := by
  induction bad with
  | @error s _ hit => have ok := no name args m s; rw [hit] at ok; cases ok
  | wait _ _ ih => exact ih

private theorem NoErrors.unmarked (no : NoErrors poll)
    (bad : Lexical.SmallStep.Current (fun (_ : Lexical.SmallStep.Activation) => (reporting poll msg).intent) c x) : False := by
  induction bad with
  | @request _ req _ _ _ _ hit =>
    cases req <;> try contradiction
    exact no.excluded hit
  | enter _ ih => exact ih

theorem NoErrors.absent (no : NoErrors poll) (err : Diagnostic src pol poll name xs x msg) : False := by
  obtain ⟨_,_,_,hit⟩ := err
  exact no.unmarked hit

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Coherent xs poll) (fit : aligned c.proc xs)

include c ok service law fit

omit ok law in
theorem no_step (no : NoErrors poll) (fail : FailsAt (c.session d cfg pol xs m h) b ts i msg) : False := by
  obtain ⟨_,_,rest,run,err⟩ := fail
  have ready := c.available (cfg := cfg) (policy := pol) (m := m) (h := h) fit service.replies (no.accepts service.linked)
  obtain ⟨_,_,go⟩ := ((Session.seen run).ready ready).now i rest
  cases err.symm.trans go

omit ok law in
theorem no_run (no : NoErrors poll) (fail : Fails (c.session d cfg pol xs m h) msg) : False := by
  obtain ⟨ts,f,err⟩ := fail
  have ready := c.available (cfg := cfg) (policy := pol) (m := m) (h := h) fit service.replies (no.accepts service.linked)
  obtain ⟨_,_,go⟩ := ready.all ts f
  cases err.symm.trans go

omit ok fit service in
theorem root_iff (L : NoErrors poll → ¬P) (R : NoErrors poll → ¬Q) (alone : c.Separated xs → (P ↔ Q)) : P ↔ Q := by
  rcases c.errors law with own|no
  · exact alone own
  · exact ⟨fun h => (L no h).elim,fun h => (R no h).elim⟩

/-- With admission decisions fixed, every worker order fails
    with the same diagnostic on the same turn. -/
theorem error_time {x : Store σ} : Diagnostic src pol poll name xs x msg ↔
    ∃ n, ∀ ticks : List Nat, ticks.length = n → ∀ i, FailsAt (c.session d cfg pol xs x.1 x.2.2) x.2.1 ticks i msg := by
  refine c.root_iff law NoErrors.absent (fun no ⟨n,r⟩ => c.no_step service fit no (r (List.range n) (by simp) 0)) ?_
  intro law
  rw [Diagnostic,reporting_eq,c.positions (cfg := cfg) ok service law fit]
  simp only [c.fails fit service (c.solo law)]
  constructor
  · rintro ⟨n,go⟩
    exact ⟨n,fun t time _ => go t time⟩
  · rintro ⟨n,go⟩
    exact ⟨n,fun t time => go t time 0⟩

theorem error_iff {x : Store σ} : Diagnostic src pol poll name xs x msg ↔
    ∃ ticks i, FailsAt (c.session d cfg pol xs x.1 x.2.2) x.2.1 ticks i msg := by
  refine c.root_iff law NoErrors.absent (fun no ⟨_,_,err⟩ => c.no_step service fit no err) ?_
  intro law
  rw [Diagnostic,reporting_eq,c.probe_iff (cfg := cfg) ok service law fit]
  simp only [c.fails fit service (c.solo law),exists_const]

omit ok law in
theorem fails_voted : Fails (c.session d cfg pol xs m h) msg ↔ Occurred (c.session d cfg pol xs m h) (rejected poll msg) := by
  let e := c.session d cfg pol xs m h
  constructor
  · rintro ⟨ticks,vote,err⟩
    obtain ⟨pre,i,_,t,⟨w,host⟩,_,run,err⟩ := run_failed.mp err
    have past : e.Seen t (w,host) := ⟨pre,vote,run⟩
    have step : e.step i (w,host) t (record i t (vote i) (fun _ => true)) = .error msg := recorded.trans err
    obtain ⟨a,loc,q,hit⟩ := c.cause fit service past step
    exact ⟨pre,vote,_,w,host,i,a,run,loc,q,hit⟩
  · rintro ⟨ticks,vote,t,w,host,i,a,run,picked,q,hit⟩
    have step : e.step i (w,host) t (record i t (vote i) (fun _ => true)) = .error msg :=
      (declined picked q service.linked).mpr hit
    exact ⟨ticks ++ [i],vote,run_failed.mpr ⟨ticks,i,[],_,_,rfl,run,recorded.symm.trans step⟩⟩

omit law in
theorem problems (free : c.Shareable xs poll) :
    (∃ b, Diagnostic src pol poll name xs (m,b,h) msg) ↔ Fails (c.session d cfg pol xs m h) msg := by
  rcases free.1.errors with solo | no
  · rw [c.fails_voted service fit,←c.requests ok service fit solo free.2]
    simp only [Diagnostic,reporting_eq]
  · exact ⟨fun ⟨_,err⟩ => (no.absent err).elim,fun bad => (c.no_run service fit no bad).elim⟩

theorem diagnostics :
    (∃ b, Diagnostic src pol poll name xs (m,b,h) msg) ↔ Fails (c.session d cfg pol xs m h) msg :=
  c.problems ok service fit (c.shareable law)

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
