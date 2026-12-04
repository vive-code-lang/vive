-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Interrupted
import ViveProofs.Scheduling.Admission.Dynamic.External.Duration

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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {trial : Poller τ} {real : Poller σ} {watch_ : Hosted.Driver τ}
  {project_ : τ → σ} {reason : τ → Option String}

def AtError (e : Session σ) := Interrupted e.driver e.graph e.cfg e.policy e.start e.initial

/-- Every order encounters this diagnostic within the given
    number of turns, counting the failing turn itself. -/
def Urgent (e : Session σ) (b : Bits) (n : Nat) (msg : String) :=
  ∀ ts : List Nat, n ≤ ts.length → AtError e b ts msg

theorem AtError.first {e : Session σ} (hit : AtError e b (List.replicate n i) msg) :
    ∃ k < n, FailsAt e b (List.replicate k i) i msg := by
  obtain ⟨pre,tick,rest,_,_,_,eq,run,err⟩ := hit
  obtain ⟨size,all_⟩ := List.eq_replicate_iff.mp eq.symm
  have same : pre = List.replicate pre.length i := List.eq_replicate_iff.mpr
    ⟨rfl,fun k m => all_ k (List.mem_append_left _ m)⟩
  have step := all_ tick (List.mem_append_right _ List.mem_cons_self)
  rw [same] at run
  rw [step] at err
  simp only [List.length_append,List.length_cons] at size
  exact ⟨_,by omega,_,_,_,run,err⟩

def actual (e : Session τ) (d : Hosted.Driver σ) (project_ : τ → σ) : Session σ := ⟨e.toSource,d,project_ e.host⟩

theorem Test.urgent {e : Session τ} {z_ : Store τ} (law : Test e.graph e.driver d project_ reason)
    (start_ : reason e.host = none) (bad : reason z_.2.2 = some msg) (time : Exact e b n slot_ z_) :
    Urgent (actual e d project_) b n msg := by
  intro ts len
  obtain ⟨_,_,_,path,_⟩ := time.ready len
  exact law.interrupted path start_ bad

end ViveProofs.Scheduling.Admission.Dynamic.External
