-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Fault.Frame
import Vive.Compiler.Correspondence.Scheduling.Recording
import Vive.Core.Reference.Interleaving.HostControl

/-! Protocol, bank and host steps preserve the active procedure.
    Dispatch resolves both children, retaining the parked caller. -/
namespace ViveProofs.Scheduling.Fault
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence.Scheduling (Runner Stepper stock driven)
open Scheduler (Activation Task World)

theorem entry (found : p.findProc? name = some q) : Resolved p (Machine.frame q args) [] :=
  ⟨member found,by simp⟩

private theorem active {a : Activation} (here : Resolved p a.frame a.stack)
    (ran : Scheduler.active p cfg policy a w = .ok (next,out)) : Located p (Raised p a w.memory) next := by
  cases active_step ran with
  | bank _ step => cases Hosted.bank_step step; exact .active here
  | protocol _ step => cases Hosted.protocol_step step <;> exact .active here
  | choice _ => exact .active here
  | fork _ launch =>
    cases launch with
    | denied _ => exact .active here
    | started _ _ left right _ =>
      exact .joining here (.active (entry (Hosted.found left))) (.active (entry (Hosted.found right)))
  | frame step => exact frame here step

def Preserves (p : Checked) (memory : σ → Memory) (move : Stepper σ) :=
  ∀ {a start next out}, Resolved p a.frame a.stack → move a start = .ok (next,out) →
    Located p (Raised p a (memory start)) next

theorem stock_preserves : Preserves p World.memory (stock p cfg policy tick) :=
  fun here ran => active here ran

private theorem activity (here : Resolved p a.frame a.stack)
    (ran : Hosted.Activity driver p cfg policy a w host next v after) :
    Located p (Raised p a w.memory) next := by
  cases ran with
  | ordinary actual => exact active here actual
  | waiting | returned => exact .active here

private theorem map_ok {x : Result α} {f : α → β} (h : x.map f = .ok y) :
    ∃ z, x = .ok z ∧ f z = y := by
  cases x with
  | error => contradiction
  | ok z => exact ⟨z,rfl,Except.ok.inj h⟩

theorem driven_preserves {d : Hosted.Driver σ} :
    Preserves p (fun state : World × σ => state.1.memory) (driven d p cfg policy f tick) := by
  rintro a ⟨w,s⟩ t ⟨v,h⟩ here ran
  unfold driven Hosted.select at ran
  split at ran <;> split at ran
  all_goals first
    | obtain ⟨⟨_,_⟩,step,eq⟩ := map_ok ran
      cases eq
      exact active here step
    | obtain ⟨⟨_,result⟩,_,rfl⟩ := map_ok ran
      exact activity here result

end ViveProofs.Scheduling.Fault
