-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Routing

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation)
open Vive.Compiler.Correspondence.Scheduling (turn forms Branch)

def pick (i : Nat) : Task → Option Activation
  | .active a => some a
  | .returned .. => none
  | .joining _ _ _ l r =>
    match turn i l r with
    | .child .left => pick (i/2) l
    | .child .right => pick (i/2) r
    | _ => none

/-- The complete routing decision for one turn. Only the
    selected subtree matters, including for fault propagation. -/
def Route (i j : Nat) : Task → Prop
  | .joining _ _ _ l r =>
    turn i l r = turn j l r ∧
    match turn i l r with
    | .child .left => Route (i/2) (j/2) l
    | .child .right => Route (i/2) (j/2) r
    | _ => True
  | _ => True

theorem Route.self (i : Nat) (t : Task) : Route i i t := by
  induction t generalizing i with
  | joining _ _ _ l r il ir =>
    refine ⟨rfl,?_⟩
    split <;> first | trivial | exact il _ | exact ir _
  | active | returned => trivial

theorem Route.pick_eq (h : Route i j t) : pick i t = pick j t := by
  induction t generalizing i j with
  | joining _ _ _ l r il ir =>
    obtain ⟨same,more⟩ := h
    simp only [pick,←same]
    split <;> rename_i e <;> first | rfl | (simp only [e] at more; first | exact il more | exact ir more)
  | active | returned => rfl

private theorem turn_eq (parity : i % 2 = j % 2) (l r : Task) : turn i l r = turn j l r := by
  open Vive.Compiler.Correspondence.Scheduling in
  unfold turn choose
  split <;> first | rfl | rw [parity]

/-- A selector can always be realized by a fresh timestamp.
    Each nested selection reads only one more low bit. -/
theorem Route.fresh (t : Task) (i start : Nat) : ∃ j ≥ start, Route i j t := by
  induction t generalizing i with
  | active | returned => exact ⟨start,Nat.le_refl _,True.intro⟩
  | joining _ _ _ l r il ir =>
    have cont : ∃ k ≥ start, match turn i l r with
        | .child .left => Route (i/2) k l
        | .child .right => Route (i/2) k r
        | _ => True := by
      split <;> first | exact il _ | exact ir _ | exact ⟨start,Nat.le_refl _,True.intro⟩
    obtain ⟨k,bound,sub⟩ := cont
    have half : (2*k+i%2)/2 = k := by omega
    exact ⟨2*k+i%2,by omega,turn_eq (by omega) _ _,by rwa [half]⟩

variable {s : σ} {f g : Activation → σ → Result (Task × σ)}

private theorem nested {b : Branch} (left : b.selected i t) (right : b.selected j t)
    (next : Scheduler.visit f (i/2) s t = Scheduler.visit g (j/2) s t) :
    Scheduler.visit f i s (b.place t) = Scheduler.visit g j s (b.place t) := by
  simp only [Branch.visit left,Branch.visit right,next]

private theorem direct (waiting : ∀ side, turn i l r ≠ .child side) :
    Scheduler.visit f i s (.joining a site cut l r) = Scheduler.visit g j s (.joining a site cut l r) := by
  induction l using forms <;> induction r using forms
  all_goals first | exact (waiting _ rfl).elim | rfl

theorem Route.visit (same : Route i j t) (respond : ∀ a, pick i t = some a → f a s = g a s) :
    Scheduler.visit f i s t = Scheduler.visit g j s t := by
  induction t generalizing i j with
  | active a => exact respond a rfl
  | returned => rfl
  | joining a site cut l r il ir =>
    obtain ⟨move,rest⟩ := same
    cases sel : turn i l r with
    | child side =>
      cases side <;> simp only [pick,sel] at respond rest
      · exact nested (b := ⟨a,site,cut,.left,r⟩) sel (move.symm.trans sel) (il rest respond)
      · exact nested (b := ⟨a,site,cut,.right,l⟩) sel (move.symm.trans sel) (ir rest respond)
    | collect | propagate => exact direct (fun _ => by rw [sel]; simp)

end ViveProofs.Scheduling.Admission.Dynamic
