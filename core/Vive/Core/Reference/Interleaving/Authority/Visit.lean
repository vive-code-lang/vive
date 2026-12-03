-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Active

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

theorem Ready.visit {store : σ → Store} (localStep : Preserves plan id cfg store next)
    (ready : Ready plan id (store w) d q t cursor) (valid : (model id).world (store w))
    (ran : Scheduler.visit next tick w t = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) (store w) task (store v) cursor := by
  induction ready generalizing tick task v with
  | active stack point => exact localStep (.active stack point) valid ran
  | done held => cases ran; exact Steady.move ⟨.done held,rfl⟩ valid
  | fault unwind => cases ran; exact Steady.move ⟨.fault unwind,rfl⟩ valid
  | joining member stack family join left right il ir =>
    rw [Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases ran
      simp only [selected]
      refine Steady.move ⟨.fault ?_,rfl⟩ valid
      intro aware
      exact ((join.ordinary aware).1 (left.faulted aware).1).elim
    · cases ran
      simp only [selected]
      refine Steady.move ⟨.fault ?_,rfl⟩ valid
      intro aware
      exact ((join.ordinary aware).2 (right.faulted aware).1).elim
    · obtain ⟨z,merge,point⟩ := join.rejoin left right family valid member
      rw [merge] at ran
      cases ran
      exact Steady.move ⟨.active stack point,rfl⟩ valid
    · split at ran <;> try split at ran
      all_goals try contradiction
      all_goals simp (disch := assumption) only [selected, *, Bool.false_eq_true, ↓reduceIte]
      all_goals obtain ⟨⟨_,_⟩,one,done_⟩ := Result.bind_ok ran
      all_goals cases done_
      all_goals first
       | have sub := il one
         obtain ⟨act,tol⟩ := sub.transition.left family
         obtain ⟨outer,change⟩ := stack.acted act
         exact ⟨.joining member outer family join sub.ready (right.stable tol), sub.world,change,sub.seen⟩
       | have sub := ir one
         obtain ⟨act,tol⟩ := sub.transition.right family
         obtain ⟨outer,change⟩ := stack.acted act
         exact ⟨.joining member outer family join (left.stable tol) sub.ready, sub.world,change,sub.seen⟩

theorem Ready.step {w : World} (ready : Ready plan id w.protocols d q t cursor) (valid : (model id).world w.protocols)
    (ran : Scheduler.step p cfg policy tick w t = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) w.protocols task v.protocols cursor :=
  ready.visit (store := World.protocols) (fun current good act => current.active_step good act) valid ran

end Vive.Core.Reference.Interleaving.Authority
