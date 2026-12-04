-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.IssuedAt
import ViveProofs.Scheduling.Admission.Dynamic.Fill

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
open Interference (bounded)
open Interference.Residency (fill world)
open Provider.Replay (Request)

/-- A permit can be tracked by its region number. Its witness
    needs only an empty descriptor at offset zero. -/
def origins (n : Nat) : Memory := {regions := Array.replicate n ByteArray.empty}

theorem origins_backed (m : Memory) : Hosted.BackedBy (fill m) (origins m.regions.size) := by
  rintro v ⟨bound,width,_⟩
  rw [getElem!_pos (origins m.regions.size).regions v.region bound] at width
  simp only [origins,Array.getElem_replicate] at width
  have zero : v.start + v.length ≤ 0 := width
  refine ⟨by simpa [fill,origins] using bound,Nat.le_trans zero (Nat.zero_le _),by simp [fill]⟩

def Assigned (p : Checked) (m : Memory) := Hosted.Workers p (origins m.regions.size) (Hosted.Isolated p.records)

theorem Assigned.compatible (here : Assigned p m t)
    (rights : ∀ a ∈ leaves (job t), Hosted.rights p a.frame.proc) : Interference.Pairs (Interference.Compatible m) t :=
  Interference.compatible (original := origins m.regions.size) (by simp [origins]) here rights

theorem no_fork (q : Request p a.frame) (linked : Linked p d poll)
    (go : take d p cfg policy i (w,h) (.active a) bits = .ok (u,v,next_)) : ∃ a', u = .active a' := by
  rw [submitted q linked] at go
  cases poll_ : poll q.leaf q.values w.memory h <;> rw [poll_] at go
  · contradiction
  rename_i result_
  obtain ⟨r,t⟩ := result_
  cases r <;> cases go <;> exact ⟨_,rfl⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
