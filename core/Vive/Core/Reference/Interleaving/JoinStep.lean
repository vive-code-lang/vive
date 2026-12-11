-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution

namespace Vive.Core.Reference.Interleaving
open Scheduler (Task Activation)

namespace Waiting
inductive Branch where
  | finish | left | right | both

def branches (l r : Task) : Branch :=
  match l,r with
  | .returned (.fault _) .., _ | _, .returned (.fault _) ..
  | .returned (.returned ..) .., .returned (.returned ..) .. => .finish
  | _,_ => match l,r with
    | .returned .., _ => .right
    | _, .returned .. => .left
    | _,_ => .both

def Branch.leftAt (b : Branch) (tick : Nat) : Prop := b = .left ∨ (b = .both ∧ tick%2 = 0)
def Branch.rightAt (b : Branch) (tick : Nat) : Prop := b = .right ∨ (b = .both ∧ tick%2 ≠ 0)

/-- Observe the result of the child selected by this tick, or the
    completion event if neither child takes a turn. -/
def Branch.pick (b : Branch) (tick : Nat) (finish left right : α) : α :=
  match b with
  | .finish => finish
  | .left => left
  | .right => right
  | .both => if tick%2 == 0 then left else right

theorem Branch.atTick (b : Branch) (tick : Nat) : b = .finish ∨ b.leftAt tick ∨ b.rightAt tick := by
  cases b <;> simp [leftAt,rightAt]
  exact Classical.em _

theorem Branch.pick_left {b : Branch} (chosen : b.leftAt tick) : b.pick tick done_ l r = l := by
  rcases chosen with rfl | ⟨rfl,even⟩
  · rfl
  · simp [pick,even]

theorem Branch.pick_right {b : Branch} (chosen : b.rightAt tick) : b.pick tick done_ l r = r := by
  rcases chosen with rfl | ⟨rfl,odd⟩
  · rfl
  · simp [pick,odd]

end Waiting

open Waiting (branches)

/-- At a parked join faults propagate left first. Two ordinary returns
    restore their grants, slots and banks together. Otherwise only the
    child selected by this tick takes a turn. -/
inductive JoinStep (go : Activation → σ → Result (Task × σ)) (tick : Nat) (w : σ)
    (a : Activation) (fork : Parallel.Site) (cut : Standard.Cut) : Task → Task → Task × σ → Prop where
  | faultLeft : JoinStep go tick w a fork cut (.returned (.fault msg) held banks) r (.returned (.fault msg) held banks,w)
  | faultRight (first : ∀ msg hs bs, l ≠ .returned (.fault msg) hs bs) :
      JoinStep go tick w a fork cut l (.returned (.fault msg) held banks) (.returned (.fault msg) held banks,w)
  | joined (grants : Scheduler.rejoin cut lc rc = .ok held) :
      JoinStep go tick w a fork cut (.returned (.returned lt xs) lc lb) (.returned (.returned rt ys) rc rb)
        (let slots := restoreArgs (restoreArgs a.frame.slots fork.left.slots xs) fork.right.slots ys
         let banks := restoreArgs (restoreArgs a.banks fork.left.slots lb) fork.right.slots rb
         (.active {a with frame := {a.frame with pc := fork.continuation lt rt,slots},held,banks},w))
  | left (chosen : (branches l r).leftAt tick) (step : Scheduler.visit go (tick/2) w l = .ok (child,z)) :
      JoinStep go tick w a fork cut l r (.joining a fork cut child r,z)
  | right (chosen : (branches l r).rightAt tick) (step : Scheduler.visit go (tick/2) w r = .ok (child,z)) :
      JoinStep go tick w a fork cut l r (.joining a fork cut l child,z)

theorem join_step (ran : Scheduler.visit go tick w (.joining a fork cut l r) = .ok out) :
    JoinStep go tick w a fork cut l r out := by
  rw [Scheduler.visit.eq_def] at ran
  dsimp only at ran
  split at ran
  · cases ran; exact .faultLeft
  · cases ran; exact .faultRight (by assumption)
  · obtain ⟨_,grants,done⟩ := Result.bind_ok ran
    cases done
    exact .joined grants
  · split at ran <;> try split at ran
    all_goals
      obtain ⟨⟨_,_⟩,step,done⟩ := Result.bind_ok ran
      cases done
      first | refine .left ?_ step | refine .right ?_ step
      simp_all [branches,Waiting.Branch.leftAt,Waiting.Branch.rightAt]

/-- The witness fixes the child priority and the complete scheduler
    result for any state carried by the leaf handler. -/
theorem JoinStep.runs (step : JoinStep go tick w a fork cut l r out) :
    Scheduler.visit go tick w (.joining a fork cut l r) = .ok out := by
  rw [Scheduler.visit.eq_def]
  dsimp only
  cases step with
  | faultLeft =>
    cases r <;> try rfl
    case returned stop _ _ => cases stop <;> rfl
  | faultRight first =>
    cases l <;> try rfl
    case returned stop _ _ => cases stop <;> first | rfl | exact (first _ _ _ rfl).elim
  | joined grants => simp only [grants,pure_bind]; rfl
  | left chosen ran | right chosen ran =>
    split <;> try simp [branches,Waiting.Branch.leftAt,Waiting.Branch.rightAt] at chosen
    split <;> try split
    all_goals simp_all [branches,Waiting.Branch.leftAt,Waiting.Branch.rightAt,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Interleaving
