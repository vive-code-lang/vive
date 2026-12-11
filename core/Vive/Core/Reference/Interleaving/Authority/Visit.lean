-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Active
import Vive.Core.Reference.Interleaving.JoinStep

/-! Composition under the actual recursive task selector. A child’s
    permitted changes preserve the represented grants of every parked
    frame and the other child. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions)

variable {id : Nat} {p : Checked} {plan : Plan p}

def Preserves (plan : Plan p) (id : Nat) (cfg : RunOptions)
    (store : σ → Store) (next : Activation → σ → Result (Task × σ)) : Prop :=
  ∀ {a d q w t v cursor}, Ready plan id (store w) d q (.active a) cursor → (model id).world (store w) →
    next a w = .ok (t,v) → Move plan id d q (action cfg a) (store w) t (store v) cursor

/-- Protocol observation follows the scheduler's branch and consumes
    one level of the tick at each nested join. -/
theorem selected_join : selected cfg tick (.joining a fork cut l r) =
    (Waiting.branches l r).pick tick none (selected cfg (tick/2) l) (selected cfg (tick/2) r) := by
  cases l
  case' returned stop _ _ => cases stop
  all_goals
    cases r
    case' returned stop _ _ => cases stop
  all_goals rfl

theorem Ready.visit {store : σ → Store} (localStep : Preserves plan id cfg store next)
    (ready : Ready plan id (store w) d q t cursor) (valid : (model id).world (store w))
    (ran : Scheduler.visit next tick w t = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) (store w) task (store v) cursor := by
  induction ready generalizing tick task v with
  | active stack point => exact localStep (.active stack point) valid ran
  | done held => cases ran; exact Steady.move ⟨.done held,rfl⟩ valid
  | fault unwind => cases ran; exact Steady.move ⟨.fault unwind,rfl⟩ valid
  | joining member stack family join left right il ir =>
    cases join_step ran with
    | faultLeft =>
      simp only [selected]
      refine Steady.move ⟨.fault ?_,rfl⟩ valid
      intro aware
      exact ((join.ordinary aware).1 (left.faulted aware).1).elim
    | faultRight _ =>
      simp only [selected]
      refine Steady.move ⟨.fault ?_,rfl⟩ valid
      intro aware
      exact ((join.ordinary aware).2 (right.faulted aware).1).elim
    | joined grants =>
      obtain ⟨_,merge,point⟩ := join.rejoin left right family valid member
      cases grants.symm.trans merge
      exact Steady.move ⟨.active stack point,rfl⟩ valid
    | left chosen one =>
      rw [selected_join,Waiting.Branch.pick_left chosen]
      have sub := il one
      obtain ⟨act,tol⟩ := sub.transition.left family
      obtain ⟨outer,change⟩ := stack.acted act
      exact ⟨.joining member outer family join sub.ready (right.stable tol),sub.world,change,sub.seen⟩
    | right chosen one =>
      rw [selected_join,Waiting.Branch.pick_right chosen]
      have sub := ir one
      obtain ⟨act,tol⟩ := sub.transition.right family
      obtain ⟨outer,change⟩ := stack.acted act
      exact ⟨.joining member outer family join (left.stable tol) sub.ready,sub.world,change,sub.seen⟩

theorem Ready.step {w : World} (ready : Ready plan id w.protocols d q t cursor) (valid : (model id).world w.protocols)
    (ran : Scheduler.step p cfg policy tick w t = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) w.protocols task v.protocols cursor :=
  ready.visit (store := World.protocols) (fun current good act => current.active_step good act) valid ran

end Vive.Core.Reference.Interleaving.Authority
