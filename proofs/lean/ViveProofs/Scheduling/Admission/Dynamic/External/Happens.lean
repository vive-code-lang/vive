-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Conflict
import ViveProofs.Scheduling.Admission.Dynamic.External.Forecast

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}

def Happens (e : Session σ) (b : Bits) (xs : Actuals) (width : Nat) : Behavior σ → Prop
  | .returned v z => ∃ ticks slots, Finished e b ticks (.returned v.isSome slots) z ∧ emitted xs.length width v slots ∧ returned xs slots
  | .failed why => ∃ ts i, FailsAt e b ts i why
  | .ongoing => e.endless b

theorem ResolvedBy.happens {out : Behavior σ} (due : ResolvedBy e b xs width n out) : Happens e b xs width out := by
  cases out with
  | ongoing => contradiction
  | failed => exact Urgent.seen due
  | returned =>
    obtain ⟨k,_,slots,time,fields⟩ := due
    exact ⟨List.range k,slots,time.ready (by simp),fields⟩

theorem ResolvedBy.only {out : Behavior σ} (r : ResolvedBy e b xs width n out) : Happens e b xs width v ↔ v = out := by
  refine ⟨?_,fun eq => eq.symm ▸ r.happens⟩
  intro seen_
  cases out with
  | ongoing => contradiction
  | failed msg =>
    cases v with
    | returned => obtain ⟨_,_,got,_⟩ := seen_; exact (Urgent.rejected r got).elim
    | ongoing => exact (Urgent.finite r seen_).elim
    | failed other =>
      obtain ⟨_,_,bad⟩ := seen_
      rw [Urgent.label r bad]
  | returned value final =>
    obtain ⟨k,_,slots,time,h,_⟩ := r
    cases v with
    | failed =>
      obtain ⟨_,_,bad⟩ := seen_
      exact (time.succeeds bad).elim
    | ongoing => exact (time.finite seen_).elim
    | returned other last =>
      obtain ⟨ts,body,go,live_,_⟩ := seen_
      obtain ⟨_,same,rfl⟩ := (time ts _ _).mp go
      obtain ⟨status,rfl⟩ := Machine.Stop.returned.inj same
      rw [Lexical.emitted.unique live_ h status]

end ViveProofs.Scheduling.Admission.Dynamic.External
