-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Progress
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Recover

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
open Machine (Frame)
open Serial (current)

theorem look_pick (t : Task) : Engine.look (job t) = (pick 0 t).map Activation.frame := by
  induction t with
  | active | returned => rfl
  | joining a site cut l r il ir =>
    simp only [pick,job,Engine.look,Interference.turn_job]
    cases turn 0 l r with
    | collect | propagate => rfl
    | child side => cases side <;> assumption

/-- An actual prefix before polling the chosen worker, which
    may be at any depth in the live task tree. -/
def Selected (e : Session σ) (bits : Bits) (ticks : List Nat) (i : Nat) (f : Frame) (x : Store σ) :=
  ∃ t w a, e.path bits ticks t (w,x.2.2) x.2.1 ∧ pick i t = some a ∧ a.frame = f ∧ w.memory = x.1

variable {e : Session σ} {x : Store σ}

theorem chosen (ok : Model e poll) :
    Selected e bits (List.replicate n 0) 0 f x ↔ Engine.Seeks (act e poll) (snapshot e.start e.initial bits) n f x := by
  constructor
  · rintro ⟨t,w,a,path,sel,rfl,mem⟩
    have look : Engine.look (job t) = some a.frame := by simp [look_pick,sel]
    have live : phase t = .live := (Interference.phase_job t).symm.trans (Engine.live look)
    obtain ⟨i,_,time,route,_⟩ := ok.walk (P := (· = 0)) (R := Projection.follows (act e poll) 0)
      (fun h _ go => by cases h; exact go) path (fun i h => (List.mem_replicate.mp h).2) e.initial_seen
    rw [time live,List.length_replicate] at route
    change Serial.Steps _ _ _ (job t,w.memory,x.2) at route
    rw [mem] at route
    exact ⟨_,route,look⟩
  · rintro ⟨u,path,look⟩
    obtain ⟨t,⟨w,h⟩,r,run,same,_⟩ := ok.realize e.initial_seen path
    obtain ⟨task,store_⟩ := Prod.mk.inj same
    change job t = u at task
    change (w.memory,r,h) = x at store_
    rw [←task,look_pick] at look
    obtain ⟨a,sel,f1⟩ := Option.map_eq_some.mp look
    subst x
    exact ⟨_,w,a,run,sel,f1,rfl⟩

open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned)
variable (c : Workers src p name target nominal) (fit : aligned c.proc xs) (service : Supplies p c.names d poll)
  {x y : Store σ}
include c fit service

theorem Workers.selects (q : Engine.Exposed p f) :
    (∃ n, (engine poll).Reaches p policy (entry c.proc xs) [] x n f y) ↔
      ∃ n, Selected (c.session d cfg policy xs x.1 x.2.2) x.2.1 (List.replicate n 0) 0 f y := by
  have known : Serial.Known p (entry c.proc xs) [] := Serial.Known.entry (selected c.toSequential)
  have ready : Model (c.session d cfg policy xs x.1 x.2.2) poll := c.coupled fit service
  simp only [chosen ready]
  exact Engine.seeks_iff c.replayable c.resolvedArms q known

end ViveProofs.Scheduling.Admission.Dynamic.External
