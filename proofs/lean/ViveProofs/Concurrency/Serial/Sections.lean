-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Order

/-! Split a left-priority path through a parked join into its two
    completed child paths and the path of the resumed caller. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference
open Interference (State Chain Move)
open Confluence (Thread Job resume)

theorem chose_right (chosen : Interference.turn 0 l r = .child .right) : ∃ ok slots, l = .done (.returned ok slots) := by
  cases l with
  | done result_ =>
    cases result_ with
    | returned => exact ⟨_,_,rfl⟩
    | fault => cases h : Interference.phase r <;> rw [Interference.turn,h] at chosen <;> cases chosen
  | live | join =>
    cases h : Interference.phase r <;> rw [Interference.turn,h] at chosen <;> cases chosen

theorem finished (chain : Steps act (.done s,m) n target) : n = 0 ∧ (.done s,m) = target := by
  apply chain.terminal
  intro _ step
  have bad := step.live
  cases s <;> contradiction

private theorem followed (h : Move act 0 t m u z) (rest : Steps act (u,z) n last) : Steps act (t,m) (n+1) last :=
  .next (show pulse act (t,m) (u,z) from h) rest

private def Sections (act : Interference.Action σ) (a : Thread) (site : Parallel.Site)
    (left right : Job) (m : σ) (n : Nat) (target : StateWith σ) :=
  ∃ i j k l r ls rs x y, i+j+(k+1) = n ∧
    Steps act (left,m) i (stop l ls x) ∧ Steps act (right,x) j (stop r rs y) ∧
    Steps act (resume a site l r ls rs,y) k target

private def top : Job → Prop
  | .join .. => False
  | _ => True

private theorem partition (chain : Steps act start n target)
    (begin_ : start = (.join a site left right,m)) (end_ : top target.1) :
    Sections act a site left right m n target := by
  induction chain generalizing left right m with
  | stop => cases begin_; exact False.elim end_
  | @next _ mid _ _ step rest ih =>
    cases begin_
    obtain ⟨node,after⟩ := mid
    change Move act 0 (.join a site left right) m node after at step
    cases step with
    | collect => exact ⟨0,0,_,_,_,_,_,_,_,by omega,.stop,.stop,rest⟩
    | left choice s =>
      obtain ⟨i,j,k,l,r,ls,rs,x,y,len,L,R,C⟩ := ih rfl end_
      exact ⟨i+1,j,k,l,r,ls,rs,x,y,by omega,followed s L,R,C⟩
    | right choice s =>
      obtain ⟨i,j,k,l,r,ls,rs,x,y,len,L,R,C⟩ := ih rfl end_
      obtain ⟨_,_,rfl⟩ := chose_right choice
      obtain ⟨rfl,eq⟩ := finished L
      cases eq
      exact ⟨0,j+1,k,_,r,_,rs,_,y,by omega,.stop,followed s R,C⟩

theorem split (chain : Steps act (.join a site left right,m) n (final result_ last)) :
    ∃ i j k l r ls rs x y, i+j+(k+1) = n ∧
      Steps act (left,m) i (stop l ls x) ∧ Steps act (right,x) j (stop r rs y) ∧
      Steps act (resume a site l r ls rs,y) k (final result_ last) :=
  partition chain rfl True.intro

theorem split_index (chain : Steps act (.join a site left right,m) n (current frame_ stack last)) :
    ∃ i j k l r ls rs x y, i+j+(k+1) = n ∧
      Steps act (left,m) i (stop l ls x) ∧ Steps act (right,x) j (stop r rs y) ∧
      Steps act (resume a site l r ls rs,y) k (current frame_ stack last) :=
  partition chain rfl True.intro

end ViveProofs.Concurrency.Serial
