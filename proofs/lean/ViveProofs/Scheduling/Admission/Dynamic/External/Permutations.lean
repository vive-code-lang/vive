-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Left
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Transfer

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)

/-- Least number of timestamps needed to attain a particular
    outcome. Distinct timestamps can express arbitrary votes. -/
def Threshold (R : List Nat → Prop) (n : Nat) :=
  (∀ ts, R ts → n ≤ ts.length) ∧ ∀ ts, ts.Nodup → n ≤ ts.length → R ts

theorem Threshold.iff (h : Threshold R n) (fresh : ts.Nodup) : R ts ↔ n ≤ ts.length := ⟨h.1 ts,h.2 ts fresh⟩

private theorem shortest {R : List Nat → Prop} {ts : List Nat} (r : R ts) :
    ∃ ys, R ys ∧ ∀ zs, R zs → ys.length ≤ zs.length := by
  by_cases h : ∃ ys, R ys ∧ ys.length < ts.length
  · obtain ⟨ys,run,lt⟩ := h
    exact shortest run
  · exact ⟨ts,r,fun ys v => Nat.le_of_not_gt (fun lt => h ⟨ys,v,lt⟩)⟩
termination_by ts.length

theorem threshold_iff {R : List Nat → Prop} (more : ∀ xs ys, R xs → ys.Nodup → xs.length ≤ ys.length → R ys) :
    (∃ xs, R xs) ↔ ∃ n, Threshold R n := by
  constructor
  · rintro ⟨ts,run⟩
    obtain ⟨ys,done,lower⟩ := shortest run
    exact ⟨ys.length,lower,fun zs => more ys zs done⟩
  · rintro ⟨n,_,h⟩
    exact ⟨List.range n,h _ List.nodup_range (by simp)⟩

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Permutable xs poll)

include c ok service law

omit ok in
theorem voted_order (done : c.ResultAt d cfg pol xs m h v n k ts vote) (fresh : ys.Nodup) (le : ts.length ≤ ys.length) :
    ∃ bits, c.ResultAt d cfg pol xs m h v n k ys (timed bits) := by
  obtain ⟨fit,slots,ls,bs,w,run,mem,answer⟩ := done
  obtain ⟨b,steps⟩ := scripted run (fun _ => true)
  have reached : Finished (c.session d cfg pol xs m h) b ts (.returned v.isSome slots) (n,_,k) := ⟨ls,bs,w,steps,mem⟩
  obtain ⟨_,ls',bs',w',path,eq⟩ := Ballots.transfer c fit service law reached le (fun _ => true)
  obtain ⟨bits,actual_⟩ := path.restore fresh
  exact ⟨bits,fit,slots,ls',bs',w',actual_,eq,answer⟩

theorem responses :
    (∃ b r, (source src pol (settled poll)).produces name xs (m,b,h) v (n,r,k)) ↔
      ∃ ticks vote, c.ResultAt d cfg pol xs m h v n k ticks vote := by
  constructor
  · rintro ⟨_,_,run⟩
    exact c.realized ok service run
  · rintro ⟨ts,vote,fit,slots,ls,bs,w,run,mem,answer⟩
    obtain ⟨b,steps⟩ := scripted run (fun _ => true)
    have reached : Finished (c.session d cfg pol xs m h) b ts (.returned v.isSome slots) (n,_,k) := ⟨ls,bs,w,steps,mem⟩
    obtain ⟨b',path⟩ := Ballots.transfer (order := List.replicate ts.length 0) c fit service law reached (by simp) (fun _ => true)
    exact ⟨b',_,(c.left_iff ok service).mpr ⟨fit,_,slots,path,answer⟩⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
