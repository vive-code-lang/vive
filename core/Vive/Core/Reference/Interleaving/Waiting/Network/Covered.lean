-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Hosted
import Vive.Core.Reference.Interleaving.Waiting.Network.Search

/-! A closed exploration covers every reached task, even when the host
    varies its choices and policy across steps. The reported declaration
    is about internal protocol waits, including the FIFO and publication. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (Task World)
open Authority (Plan Ready Path)

variable {p : Checked} {plan : Plan p} {id : Nat} {w v : World}

structure Covered (p : Checked) (root : CheckedProc) where
  states : List State
  start : initial root ∈ states
  admits : ∀ s ∈ states, ∀ empty_, ¬ stops p s.2 empty_ s.1
  closed : ∀ s ∈ states, ∀ u ∈ moves p s.2 s.1, u ∈ states

private theorem accepts (ran : successors p s = .ok xs) :
    xs = moves p s.2 s.1 ∧ ∀ empty_, ¬ stops p s.2 empty_ s.1 := by
  unfold successors at ran
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  rename_i both
  cases ran
  exact ⟨rfl,fun empty_ h => both (by cases empty_ <;> simp [h])⟩

def certify (p : Checked) (root : CheckedProc) : Result (Covered p root) :=
  match ran : explore p root with
  | .error why => .error why
  | .ok states =>
    have checked := Analysis.Reachable.reachableFromRoots_exact ran
    have start := (checked.2.1 _).mpr (Analysis.Reachable.Reach.root List.mem_cons_self)
    .ok ⟨states,start,fun s here => by
      obtain ⟨_,ran,_⟩ := checked.2.2 s here
      exact (accepts ran).2,fun s here => by
      obtain ⟨_,ran,done⟩ := checked.2.2 s here
      rwa [(accepts ran).1] at done⟩

private theorem Covered.motion (ok : Covered p root) (here : state t w ∈ ok.states)
    (move : Motion p wait_ t w.protocols u v.protocols) : state u v ∈ ok.states := by
  rcases move with edge | ⟨_,eq,same⟩
  · exact ok.closed _ here _ edge
  · simpa only [state,eq,same] using here

theorem Covered.step (ok : Covered p root) (here : state t w ∈ ok.states) (ready : Ready plan id w.protocols d q t)
    (step : Authority.Step p t w act u v) : state u v ∈ ok.states := by
  by_cases live : ongoing t
  · cases step with
    | stock ran => exact ok.motion here (visit (ordinaryVisit (pause := False)) ready live ran)
    | provider ran => exact ok.motion here (hosted ready live ran)
  · cases t <;> try contradiction
    cases step <;> rename_i run <;> cases run <;> exact here

theorem Covered.path (ok : Covered p root) (here : state t w ∈ ok.states) (ready : Ready plan id w.protocols d q t)
    (valid : (Authority.model id).world w.protocols) (ran : Path p t w acts u v) : state u v ∈ ok.states := by
  induction ran with
  | nil => exact here
  | next step _ ih =>
    have move := ready.advance valid step
    exact ih (ok.step here ready step) move.ready move.world

theorem Covered.enabled (ok : Covered p root) (here : state t w ∈ ok.states) (ready : Ready plan id w.protocols d q t) :
    ¬ Deadlocked cfg w.protocols t := by
  intro dead
  exact ok.admits _ here _ (mayStop ready ((stalled_iff _).mpr dead))

end Vive.Core.Reference.Interleaving.Waiting.Network
