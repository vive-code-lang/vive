-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Activation
import Vive.Core.Reference.Interleaving.Context

/-! Every nonwaiting tick at an unfinished worker tree projects onto
    one of the control edges. The lemma also serves the hosted runner,
    where a provider can independently suspend its own activation. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (Activation World Task)
open Authority (Plan Ready Store action)
open Runtime.Service (RunOptions)

def Motion (p : Checked) (wait : Prop) (t : Task) (g : Store) (u : Task) (h : Store) :=
  (cursor u,signals h) ∈ moves p (signals g) (cursor t) ∨
    wait ∧ cursor u = cursor t ∧ signals h = signals g

variable {p : Checked} {plan : Plan p} {id : Nat}

private theorem Motion.left (m : Motion p pending l g u h) :
    Motion p pending (.joining a site k l r) g (.joining a site k u r) h := by
  rcases m with moved | ⟨can,same,local_⟩
  · exact .inl (selectedLeft moved)
  · exact .inr ⟨can,by simp only [cursor,same],local_⟩

private theorem Motion.right (m : Motion p pending r g u h) :
    Motion p pending (.joining a site k l r) g (.joining a site k l u) h := by
  rcases m with moved | ⟨can,same,local_⟩
  · exact .inl (selectedRight moved)
  · exact .inr ⟨can,by simp only [cursor,same],local_⟩

def Observes (plan : Plan p) (id : Nat) (cfg : RunOptions) (pause : Prop) (store : σ → Store)
    (next : Activation → σ → Result (Task × σ)) :=
  ∀ {a w d q u v}, Ready plan id (store w) d q (.active a) → next a w = .ok (u,v) →
    Motion p (pause ∨ blocks (store w) (action cfg a)) (.active a) (store w) u (store v)

private theorem leftFault : settle name pc ks cut .fault c = some .fault := by cases c <;> rfl

private theorem rightFault : settle name pc ks cut c .fault = some .fault := by cases c <;> rfl

private theorem ongoing_child (l r : Task) :
    ((branches l r).leftAt tick → ongoing l) ∧ ((branches l r).rightAt tick → ongoing r) := by
  cases l
  case' returned stop _ _ => cases stop
  all_goals
    cases r
    case' returned stop _ _ => cases stop
  all_goals simp [branches,Branch.leftAt,Branch.rightAt,ongoing]

theorem visit {store : σ → Store} (local_ : Observes plan id cfg pause store next)
    (ready : Ready plan id (store w) d q t) (pending_ : ongoing t)
    (ran : Scheduler.visit next tick w t = .ok (u,v)) :
    Motion p (pause ∨ blocked cfg (store w) t tick) t (store w) u (store v) := by
  induction ready generalizing tick u v with
  | active ks point => exact local_ (.active ks point) ran
  | done | fault => contradiction
  | joining member ks fam joined l r il ir =>
    cases join_step ran with
    | faultLeft => exact .inl (settled leftFault)
    | faultRight => exact .inl (settled rightFault)
    | joined raw =>
      have result := joinReader raw
      refine .inl (settled ?_)
      simp only [cursor,settle,result,Option.map]
      rfl
    | left chosen run =>
      rw [blocked,Authority.selected_join,Branch.pick_left chosen]
      exact (il ((ongoing_child _ _).1 chosen) run).left
    | right chosen run =>
      rw [blocked,Authority.selected_join,Branch.pick_right chosen]
      exact (ir ((ongoing_child _ _).2 chosen) run).right

theorem ordinaryVisit : Observes plan id cfg pause World.protocols (Scheduler.active p cfg policy) := by
  intro a w d q u v live ran
  by_cases stop : blocks w.protocols (action cfg a)
  · have wait := blocked_step (policy := policy) (tick := 0) live stop
    cases ran.symm.trans wait
    exact .inr ⟨.inr stop,rfl,rfl⟩
  · cases live with
    | active _ point => exact .inl (active point stop ran)

theorem step (ready : Ready plan id w.protocols d q t) (pending_ : ongoing t)
    (ran : Scheduler.step p cfg policy tick w t = .ok (u,v)) (can : ¬ blocked cfg w.protocols t tick) :
    state u v ∈ moves p (signals w.protocols) (cursor t) := by
  rcases visit (ordinaryVisit (pause := False)) ready pending_ ran with edge | ⟨bad,_⟩
  · exact edge
  · rcases bad with h | h <;> contradiction

end Vive.Core.Reference.Interleaving.Waiting.Network
