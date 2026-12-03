-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Fairness.Bound

/-! # The stock scheduler serves each live subtree within its period

    At any successful prefix, a live subtree at depth d receives
    its first next visit in fewer than 2^d intervening turns. Its
    own visit starts with the shared world as it stands after those
    turns. A join is itself live until its result is collected. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

open Runnable (boot)
open External (Needs History Session State)
open Vive.Runtime.Service (RunOptions)

def First (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (path : List Bool) (child t : Task) (w : World) (start : Nat) :=
  ∃ wait < period path, ∃ u v next z,
    Schedule.run p cfg policy t w (List.range' start wait) = .ok (u,v) ∧ subtree path u = some child ∧
    Picks (start+wait) path u ∧ Scheduler.step p cfg policy (start+wait) v u = .ok (place next path u,z) ∧
    Scheduler.step p cfg policy ((start+wait) / period path) v child = .ok (next,z)

private theorem authorized {e : Session Unit} {s : State Unit}
    (run : e.run Hosted.closed t s ticks = .ok (u,z)) : History e Hosted.closed t s ticks u z := by
  induction ticks generalizing t s with
  | nil => cases run; exact .empty
  | cons i tail ih =>
    obtain ⟨⟨_,_⟩,step,rest⟩ := Result.bind_ok run
    refine .step ?_ step (ih rest)
    intro _ _ _ _ bad
    contradiction

private theorem stockStep (ran : Hosted.step Hosted.closed p cfg policy i (w,()) t = .ok (u,v,())) :
    Scheduler.step p cfg policy i w t = .ok (u,v) := by
  have single : Hosted.run Hosted.closed p cfg policy t (w,()) [i] = .ok (u,v,()) := by
    rw [Hosted.run,ran]
    rfl
  obtain ⟨⟨_,_⟩,step,eq⟩ := Result.bind_ok (Runnable.stockRun single)
  cases eq
  exact step

theorem slot {xs ys : List Nat} (eq : List.range' start n = xs++i::ys) :
    xs.length < n ∧ xs = List.range' start xs.length ∧ i = start + xs.length := by
  induction xs generalizing start n with
  | nil =>
    cases n <;> simp [List.range'_succ] at eq
    exact ⟨by simp,rfl,eq.1.symm⟩
  | cons a tail ih =>
    cases n <;> simp [List.range'_succ] at eq
    obtain ⟨lt,same,hit⟩ := ih eq.2
    refine ⟨by simp; omega,?_,by simp; omega⟩
    rw [List.length_cons,List.range'_succ,←same,eq.1]

def environment (c : External.Plan p name src) (cfg : RunOptions) (policy : RunPolicy) :=
  c.environment cfg policy (fun _ _ => true) (fun (_ : Unit) _ => 0)

theorem available {c : External.Plan p name src} (need : Needs c.method p c.root args mem (fun _ => 0))
    (run : Schedule.run p cfg policy (boot c.root args mem).1 (boot c.root args mem).2 ticks = .ok (t,w)) :
    Ready (environment c cfg policy) Hosted.closed t (w,()) := by
  have start : Ready (environment c cfg policy) Hosted.closed (boot c.root args mem).1 ((boot c.root args mem).2,()) :=
    initial (c := c) (bond := fun _ _ => 0) need
  exact start.after (authorized (Hosted.ordinarySchedule run))

theorem stock {c : External.Plan p name src} (need : Needs c.method p c.root args mem (fun _ => 0))
    (closed : External.closed p c.names)
    (run : Schedule.run p cfg policy (boot c.root args mem).1 (boot c.root args mem).2 ticks = .ok (t,w))
    (here : subtree path t = some child) (live : phase child = .live) (start : Nat) :
    First p cfg policy path child t w start := by
  have ready := available need run
  obtain ⟨xs,i,ys,u,⟨v,_⟩,next,⟨z,_⟩,eq,skip,pick,move,take⟩ :=
    ready.stock (start := start) here live (ready.valid.closed closed)
  obtain ⟨lt,same,rfl⟩ := slot eq
  refine ⟨xs.length,lt,u,v,next,z,?_,skip.still,pick,stockStep move,stockStep take⟩
  rw [←same]
  exact Runnable.stockRun skip.history.run

end ViveProofs.Concurrency.Fairness
