-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication
import ViveProofs.Concurrency.Communication.Balanced

/-! # Scheduling the two actors of a critical pair

    Two freshly selected leaves admit either order. The same
    branch constructors restore the physical parent and the
    exact sibling while each handler runs. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Closure
open Authority (Store runtime event)
open Vive.Channel (Queue Side)
open Vive.Runtime.Service (RunOptions)

open Interference (Chain Source)
open Interference.Full (Handler Stock Reached)
open Scheduler (visit)

structure Fork where
  parent : Activation
  site : Parallel.Site
  cut : Vive.Standard.Cut
  reversed : Bool

def Fork.place (s : Fork) (l r : Task) :=
  if s.reversed then Task.joining s.parent s.site s.cut r l else .joining s.parent s.site s.cut l r

def Fork.pick (s : Fork) (i : Nat) := (i % 2 == 0) != s.reversed

variable {f : Handler World} {s : Fork}

theorem Fork.visit (s : Fork) (i : Nat) :
    Scheduler.visit f i w (s.place (.active a) (.active b)) =
      if s.pick i then (f a w).map (fun (u,z) => (s.place u (.active b),z))
      else (f b w).map (fun (u,z) => (s.place (.active a) u,z)) := by
  obtain ⟨_,_,_,side⟩ := s
  cases side <;> by_cases parity : i%2=0 <;>
    simp [Scheduler.visit,Fork.pick,Fork.place,parity,bind,Except.bind,Except.map,pure,Except.pure]
  all_goals split <;> rfl

private theorem mapped {x : Result α} {f : α → β} (h : x.map f = .ok y) : ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> first | contradiction | exact ⟨_,rfl,Except.ok.inj h⟩

theorem Fork.choice (go : Scheduler.visit f i w (s.place (.active a) (.active b)) = .ok (t,z)) :
    (∃ u, f a w = .ok (u,z) ∧ t = s.place u (.active b)) ∨
    (∃ v, f b w = .ok (v,z) ∧ t = s.place (.active a) v) := by
  rw [s.visit] at go
  split at go
  all_goals obtain ⟨⟨_,_⟩,m,eq⟩ := mapped go
  all_goals cases eq
  · exact .inl ⟨_,m,rfl⟩
  · exact .inr ⟨_,m,rfl⟩

theorem Fork.live (s : Fork) (l r : Task) : Vive.Compiler.Correspondence.Scheduling.phase (s.place l r) = .live := by
  unfold Fork.place; split <;> rfl

abbrev source (c : Source) := productive c.graph c.cfg c.policy

theorem Fork.first {c : Source} (prior : Reached c (s.place (.active a) (.active b),w))
    (x : source c a w = .ok (u,z)) : Edge c (s.place (.active a) (.active b),w) (s.place u (.active b),z) := by
  refine ⟨prior,s.live _ _,s.reversed.toNat,?_⟩
  have h : s.pick s.reversed.toNat := by unfold Fork.pick; cases s.reversed <;> rfl
  unfold source at x
  rw [s.visit,if_pos h,x]
  rfl

theorem Fork.second {c : Source} (prior : Reached c (s.place (.active a) (.active b),w))
    (x : source c b w = .ok (u,z)) : Edge c (s.place (.active a) (.active b),w) (s.place (.active a) u,z) := by
  refine ⟨prior,s.live _ _,(!s.reversed).toNat,?_⟩
  have h : ¬s.pick (!s.reversed).toNat := by unfold Fork.pick; cases s.reversed <;> decide
  unfold source at x
  rw [s.visit,if_neg h,x]
  rfl

theorem reached {c : Source} {x y : Stock} (move : Edge c x y) : Reached c y := by
  obtain ⟨prev,_,_,take⟩ := move
  exact prev.next (step_iff.mp take).1

end Closure

end ViveProofs.Concurrency.Communication
