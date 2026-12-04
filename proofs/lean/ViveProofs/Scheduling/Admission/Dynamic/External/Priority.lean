-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Touch
import ViveProofs.Scheduling.Admission.Dynamic.External.Diagnostic
import ViveProofs.Scheduling.Admission.Dynamic.External.Queries
import ViveProofs.Scheduling.Admission.Dynamic.External.Errors

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep.Intent (seeks)

theorem Touch.occurred {e : Session σ} (hit : Touch e (watch f) b ts i) : Occurred e f := by
  obtain ⟨_,_,⟨t,w,a,path,sel,rfl,mem⟩,q,at_⟩ := hit
  obtain ⟨ys,voter,_,run⟩ := path.reproducible
  exact ⟨ys,timed voter,t,w,_,i,a,run,sel,q,by rw [mem]; exact at_⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (fit : aligned c.proc xs)

include c ok service fit

omit ok in
theorem failed_at :
    FailsAt (c.session d cfg pol xs m h) bits ticks i msg ↔
      Touch (c.session d cfg pol xs m h) (watch (rejected poll msg)) bits ticks i := by
  constructor
  · rintro ⟨t,⟨w,s⟩,rest,path,bad⟩
    obtain ⟨a,sel,q,hit⟩ := c.cause fit service (Session.seen path) bad
    exact ⟨a.frame,(w.memory,rest,s),⟨t,w,a,path,sel,rfl,rfl⟩,q,hit⟩
  · rintro ⟨_,x,⟨t,w,a,path,sel,rfl,mem⟩,q,hit⟩
    refine ⟨t,_,_,path,(declined sel q service.linked).mpr ?_⟩
    rw [mem]
    exact hit

/-- A diagnostic observed on the left-priority schedule
    is exactly a source diagnostic, even for a supplier that
    shares state or memory with a concurrent invocation. -/
theorem first_error {x : Store σ} :
    Diagnostic src pol poll name xs x msg ↔ ∃ n, FailsAt (c.session d cfg pol xs x.1 x.2.2) x.2.1 (List.replicate n 0) 0 msg := by
  simp only [Diagnostic,reporting_eq,c.failed_at service fit]
  exact c.left_touch ok service fit _

theorem issues {x : Store σ} (f : Notice σ) (hit : seeks (source src pol (settled poll)) (during poll (watch f)).intent name xs x) :
    Occurred (c.session d cfg pol xs x.1 x.2.2) f := by
  obtain ⟨n,now⟩ := (c.left_touch (cfg := cfg) ok service fit _).mp hit
  exact now.occurred

theorem raises {x : Store σ} (hit : Diagnostic src pol poll name xs x msg) : Fails (c.session d cfg pol xs x.1 x.2.2) msg := by
  rw [c.fails_voted service fit]
  rw [Diagnostic,reporting_eq] at hit
  exact c.issues ok service fit _ hit

end Workers

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) {poll : Poller σ} {d : Hosted.Driver σ}
  (ok : c.workers.valid xs) (fit : aligned c.workers.proc xs)
include c ok fit

theorem issues (service : Supplies c.graph c.workers.names d poll) (hit : Reaches (src.map meaning) name poll pol xs m h request_) :
    Queries compiled target d cfg pol xs m h request_ := by
  rw [Queries,c.at_root]
  rw [c.origin] at hit
  obtain ⟨_,_,eq,seen_⟩ := hit
  cases Except.ok.inj eq
  exact c.workers.issues ok service fit _ seen_

theorem raises (service : Supplies c.graph c.workers.names d poll) (err : Diagnostics (src.map meaning) name poll pol xs m h msg) :
    Failing compiled target d cfg pol xs m h msg := by
  rw [Failing,c.at_root]
  rw [c.origin] at err
  obtain ⟨_,_,eq,seen_⟩ := err
  cases Except.ok.inj eq
  exact c.workers.raises ok service fit seen_

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
