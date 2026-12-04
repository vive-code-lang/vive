-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Peers
import ViveProofs.Scheduling.Admission.Dynamic.External.Inside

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
open Interference (Independent Commute bodies eachGate Member)
open Confluence (Thread Job)
open Provider.Replay (Request request?)
variable {poll : Poller σ}
open Interference.Residency (fill world)

theorem Portable.copies {a : Activation} (port : Portable poll) (linked : Linked p d poll) (q : Request p a.frame) :
    Fill.Copies d p cfg policy a s bits := by
  obtain ⟨w,h⟩ := s
  intro u z go
  rw [submitted q linked,port _ _ w.memory h w.memory] at go
  change take d p cfg policy 0 (world w,h) (.active a) bits = _ ∧ _
  rw [submitted q linked,port _ _ w.memory h (world w).memory]
  cases reply : poll q.leaf q.values w.memory h <;> rw [reply] at go
  · contradiction
  rename_i pair
  obtain ⟨val,k⟩ := pair
  cases val <;> cases go <;> exact ⟨rfl,rfl⟩

theorem Portable.turn (port : Portable poll) (linked : Linked p d poll) (fit : Fill.Fit t)
    (go : take d p cfg policy i s t bits = .ok (u,z)) :
    take d p cfg policy i (Fill.state s) t bits = .ok (u,Fill.state z) ∧ Fill.extent z = Fill.extent s := by
  apply Fill.copied (go := go)
  intro a loc
  cases h : request? p a.frame with
  | none => exact Fill.ordinary h (fit _ (pick_mem loc))
  | some q => exact port.copies linked q

end ViveProofs.Scheduling.Admission.Dynamic.External
