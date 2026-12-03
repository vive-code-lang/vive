-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Fairness.Service
import Vive.Core.Reference.Interleaving.Waiting.Fair

/-! A live worker at depth d receives a turn in every following
    interval of 2^d stock ticks, provided the required replies
    arrive. A recurrent sequence also reaches the worker in a
    finite interval. These results identify the selected step,
    including a possible provider suspension or protocol wait. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

open External (State Session History Supplied)
open Hosted (Driver)

variable {σ : Type} {e : Session σ} {d : Driver σ} {s : State σ}

def Visited (e : Session σ) (d : Driver σ) (path : List Bool) (child t : Task) (start : State σ) (ticks : List Nat) :=
  ∃ before i rest u z next after, ticks = before++i::rest ∧ Skipped e d path child t start before u z ∧
    Picks i path u ∧ e.step d i u z = .ok (place next path u,after) ∧
    Hosted.step d e.program e.cfg e.policy (i / period path) z child (e.admit i) = .ok (next,after)

theorem Served.visited (served : Served e d path child t s ticks) (whole : History e d t s ticks last final_) :
    Visited e d path child t s ticks := by
  obtain ⟨xs,i,ys,u,z,rfl,before,pick⟩ := served
  obtain ⟨_,_,front,end_⟩ := whole.take
  cases front.run.symm.trans before.history.run
  cases end_ with
  | step _ take _ =>
    obtain ⟨next,local_,eq,_⟩ := pick.moved before.still take
    exact ⟨xs,i,ys,u,z,next,_,rfl,before,pick,eq ▸ take,local_⟩

theorem Ready.visited (ready : Ready e d t s) (here : subtree path t = some child) (live : phase child = .live)
    (cover : Covers path ticks) (answers : Supplied e d t s ticks) : Visited e d path child t s ticks := by
  obtain ⟨_,_,hist⟩ := ready.valid.history answers
  exact (ready.serves here live cover answers).visited hist

theorem Ready.stock (ready : Ready e d t s) (here : subtree path t = some child) (live : phase child = .live)
    (answers : Supplied e d t s (List.range' start (period path))) : Visited e d path child t s (List.range' start (period path)) :=
  ready.visited here live (ascending path start) answers

def interval (choice : Nat → Nat) (start n : Nat) := (List.range' start n).map choice

theorem recurrent (fair : Waiting.Recurrent choice) (path : List Bool) (start : Nat) :
    ∃ n, Covers path (interval choice start n) := by
  obtain ⟨k,found⟩ := fair path.length start (lane path)
  change choice (start+k) % period path = lane path % period path at found
  rw [Nat.mod_eq_of_lt (lane_lt path)] at found
  exact ⟨k+1,_,List.mem_map.mpr ⟨start+k,List.mem_range'.mpr ⟨k,by omega,by omega⟩,rfl⟩,found⟩

theorem Ready.fair (ready : Ready e d t s) (here : subtree path t = some child) (live : phase child = .live)
    (fair : Waiting.Recurrent choice) (answers : ∀ n, Supplied e d t s (interval choice start n)) :
    ∃ n, Visited e d path child t s (interval choice start n) := by
  obtain ⟨n,covers⟩ := recurrent fair path start
  exact ⟨n,ready.visited here live covers (answers n)⟩

end ViveProofs.Concurrency.Fairness
