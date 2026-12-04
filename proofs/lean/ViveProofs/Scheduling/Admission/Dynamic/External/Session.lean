-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Active
import ViveProofs.Scheduling.Admission.Dynamic.Tracks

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
variable {e : Session σ} {poll : Poller σ}

abbrev snapshot := @Projection.data σ _ _ Projection.hosted
abbrev act (e : Session σ) (poll : Poller σ) := (engine poll).action e.graph e.cfg e.policy
abbrev Model (e : Session σ) (poll : Poller σ) := e.Tracks Projection.hosted (act e poll)

theorem tracks (connected : Linked e.graph e.driver poll) (ready : e.ready e.start e.initial)
    (safe : ∀ {t s}, e.Seen t s → Clean (job t) ∧ ∀ a ∈ leaves (job t), supports a) : Model e poll :=
  Session.Tracks.of_progress ready (fun known live one => projects connected live (safe known).1 (safe known).2 one)

def Finished (e : Session σ) (b : Bits) (ticks : List Nat) (tag : Machine.Stop) (z : Store σ) :=
  ∃ hs bs w, e.path b ticks (.returned tag hs bs) (w,z.2.2) z.2.1 ∧ w.memory = z.1

theorem Finished.same {e : Session σ} (one : Finished e b ts result_ x_) (two : Finished e b ts result' y_) :
    result_ = result' ∧ x_ = y_ := by
  obtain ⟨_,_,_,x,mem⟩ := one
  obtain ⟨_,_,_,y,m'⟩ := two
  obtain ⟨out,same_⟩ := Prod.mk.inj (x.unique y)
  obtain ⟨st,bits_⟩ := Prod.mk.inj same_
  obtain ⟨w,host⟩ := Prod.mk.inj st
  exact ⟨(Task.returned.inj out).1,Prod.ext (mem.symm.trans (w ▸ m')) (Prod.ext bits_ host)⟩

theorem finished (ok : Model e poll) (done : Finished e bits (List.replicate n 0) out x) :
    ∃ k ≤ n, Serial.Steps (act e poll) (snapshot e.start e.initial bits) k (Serial.final out x) := by
  obtain ⟨_,_,w,run,same⟩ := done
  obtain ⟨k,le,path,_⟩ := ok.left run
  refine ⟨k,le,?_⟩
  change Serial.Steps _ _ k (Serial.final out (w.memory,x.2)) at path
  rw [same] at path
  exact path

theorem complete (ok : Model e poll) (path : Serial.Steps (act e poll) (snapshot e.start e.initial bits) n (Serial.final out x)) :
    Finished e bits (List.replicate n 0) out x := by
  obtain ⟨t,⟨w,host⟩,b,run,eq,_⟩ := ok.realize e.initial_seen path
  obtain ⟨job_,state⟩ := Prod.mk.inj eq
  obtain ⟨hs,bs,rfl⟩ := Confluence.job.done job_
  cases state
  exact ⟨hs,bs,w,run,rfl⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
