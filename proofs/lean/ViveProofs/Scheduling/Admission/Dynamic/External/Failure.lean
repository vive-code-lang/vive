-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Session

namespace ViveProofs.Scheduling.Admission.Dynamic.External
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

def Fails (e : Session σ) (msg : String) := ∃ ticks vote, e.run ticks vote = .error msg

theorem run_failed :
    Hosted.run d p cfg policy t s ticks vote = .error msg ↔
      ∃ pre i after u v, ticks = pre ++ i :: after ∧ Hosted.run d p cfg policy t s pre vote = .ok (u,v) ∧
        Hosted.step d p cfg policy i v u (vote i) = .error msg := by
  constructor
  · intro bad
    induction ticks generalizing t s with
    | nil => cases bad
    | cons tick rest ih =>
      rw [Hosted.run] at bad
      cases first_ : Hosted.step d p cfg policy tick s t (vote tick) with
      | error err =>
        rw [first_] at bad
        exact ⟨[],tick,rest,t,s,rfl,rfl,first_.trans bad⟩
      | ok now =>
        obtain ⟨q,w⟩ := now
        rw [first_] at bad
        obtain ⟨pre,i,after,u,v,rfl,ok,err⟩ := ih bad
        exact ⟨tick::pre,i,after,u,v,rfl,by rw [Hosted.run,first_]; exact ok,err⟩
  · rintro ⟨pre,i,after,u,v,rfl,ok,err⟩
    induction pre generalizing t s with
    | nil => cases ok; rw [List.nil_append,Hosted.run,err]; rfl
    | cons tick rest ih =>
      obtain ⟨⟨q,w⟩,one,tail⟩ := Result.bind_ok ok
      rw [List.cons_append,Hosted.run,one]
      exact ih tail

end ViveProofs.Scheduling.Admission.Dynamic.External
