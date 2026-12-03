-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Delay

/-! Select corresponding leaves under nested joins. Every inserted jump
    repeats the tick of the selected action, so the corresponding sibling
    remains parked throughout the matching segment. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task)

private theorem settle {f : Stepper σ} {g : Stepper τ}
    (frame : Activations p scope a b) (sites : Joins p scope a.frame.proc b.frame.proc u v)
    (left : Tasks p scope l l') (right : Tasks p scope r r')
    (states : rel x y) (ready : ∀ side, turn tick l r ≠ .child side) :
    Advance p scope rel (Scheduler.visit f tick x (.joining a u cut l r))
      (Scheduler.visit g tick y (.joining b v cut l' r')) := by
  rw [Scheduler.visit.eq_def,Scheduler.visit.eq_def]
  cases left <;> cases right <;> dsimp only
  all_goals first
    | exact ⟨.fault,states⟩
    | exact (ready _ rfl).elim
    | (apply Results.shared; intro held
       rw [frame.slots,frame.banks,sites.left,sites.right]
       exact ⟨.active (frame.restart (sites.resume _ _) _ held _),states⟩)

theorem Tasks.coupled (h : Tasks p scope t u) (handlers : Handlers p scope rel f g) (hosts : rel s v) :
    Coupled p scope rel f g tick t s u v := by
  induction h generalizing tick with
  | active here => exact handlers.coupled hosts here
  | ret => exact .common rfl ⟨.ret,hosts⟩
  | fault => exact .common rfl ⟨.fault,hosts⟩
  | @joining a b i j l l' r r' cut parked joins left right il ir =>
    have route : turn tick l r = turn tick l' r' := by rw [turn,turn,left.phase_eq,right.phase_eq]
    cases choice : turn tick l r with
    | child side =>
      have choice' := route.symm.trans choice
      cases side with
      | left =>
        exact Coupled.nest ⟨a,i,cut,.left,r⟩ ⟨b,j,cut,.left,r'⟩ rfl choice choice'
          (fun _ _ next => .joining parked joins next right) il
      | right =>
        exact Coupled.nest ⟨a,i,cut,.right,l⟩ ⟨b,j,cut,.right,l'⟩ rfl choice choice'
          (fun _ _ next => .joining parked joins left next) ir
    | collect _ _ | propagate _ =>
      apply Coupled.common
      · simp only [action,←route,choice]
      · exact settle parked joins left right hosts (by simp [choice])

theorem Tasks.transfer (h : Tasks p scope t u) (handlers : Handlers p scope rel f g) (hosts : rel s v) :
    Transfers p scope rel f g tick t s u v := by
  cases h.coupled (tick := tick) handlers hosts with
  | common label step => exact Transfers.same label step
  | source jump next =>
    rw [Transfers,jump.silent,jump.ran]
    exact ⟨_,.stay,next,hosts⟩
  | target jump next =>
    obtain ⟨out,span,pair⟩ := next.transfer (tick := tick) handlers hosts
    exact ⟨out,.delay jump.silent jump.ran jump.unchanged span,pair⟩
termination_by remaining u
decreasing_by exact jump.decreases

end Vive.Compiler.Correspondence.Scheduling
