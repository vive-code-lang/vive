-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Execution
import Vive.Analysis.IOOrder

/-! Finite successful steps of the actual fallible IO import traversal. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open scoped Vive.Analysis.IOOrder
open Lean.Order

def Passed (action : Fallible α) (u : IO.RealWorld) (x : α) (v : IO.RealWorld) := Returned action.run u (.ok x) v

namespace Passed

theorem bind_iff {act : Fallible α} {next : α → Fallible β} :
    Passed (act >>= next) u z v ↔ ∃ x t, Passed act u x t ∧ Passed (next x) t z v := by
  change Returned (act.run >>= ExceptT.bindCont next) u (.ok z) v ↔ _
  rw [Returned.then_]
  constructor
  · rintro ⟨res,t,read,rest⟩
    cases res with
    | error e => cases (Returned.given.mp rest).1
    | ok x => exact ⟨x,t,read,rest⟩
  · rintro ⟨x,t,read,rest⟩
    exact ⟨.ok x,t,read,rest⟩

@[simp] theorem given : Passed (pure x) u y v ↔ x = y ∧ u = v := by
  change Returned (pure (Except.ok x : Except String _)) u (.ok y) v ↔ _
  simp

@[simp] theorem failed (msg : String) : ¬ Passed (throwThe String msg) u x v := by intro bad; cases (Returned.given.mp bad).1

theorem admitted {f : IO α} : Passed (ExceptT.lift f) u x v ↔ Returned f u x v := by
  change EStateM.map (Except.ok : α → Except String α) f u = .ok (.ok x) v ↔ _
  cases h : f u <;> simp [EStateM.map,Returned,h]

end Passed

open Vive.Analysis.IOOrder (loop)

inductive Steps (f : α → Fallible (ForInStep α)) : α → IO.RealWorld → α → IO.RealWorld → Prop
  | done (one : Passed (f x) u (.done y) v) : Steps f x u y v
  | next (one : Passed (f x) u (.yield y) t) (rest : Steps f y t z v) : Steps f x u z v

private theorem sound (f : α → Fallible (ForInStep α)) :
    ∀ x u z v, Passed (loop f x) u z v → Steps f x u z v := by
  let valid (x : α) (a : Fallible α) := ∀ u z v, Passed a u z v → Steps f x u z v
  apply Vive.Analysis.IOOrder.loop.fixpoint_induct f (fun k => ∀ x, valid x (k x))
  · apply admissible_pi_apply valid
    intro x
    apply admissible_pi_apply (fun u (res : Vive.Analysis.IOOrder.Result (Except String α)) =>
      ∀ z v, res = .ok (.ok z) v → Steps f x u z v)
    intro u
    apply admissible_flatOrder
    intro _ _ bad
    cases bad
  intro k ih x u z v run
  obtain ⟨move,t,step,rest⟩ := Passed.bind_iff.mp run
  cases move with
  | done y =>
    obtain ⟨rfl,rfl⟩ := Passed.given.mp rest
    exact .done step
  | yield y => exact .next step (ih _ _ _ _ rest)

theorem loop_iff : Passed (loop f x) u z v ↔ Steps f x u z v := by
  refine ⟨sound _ _ _ _ _,?_⟩
  intro steps
  induction steps with
  | done one => rw [loop]; exact Passed.bind_iff.mpr ⟨_,_,one,rfl⟩
  | next one rest ih => rw [loop]; exact Passed.bind_iff.mpr ⟨_,_,one,ih⟩

end Lexical

end ViveProofs.Diagnostics.Editor
