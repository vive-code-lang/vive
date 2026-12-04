-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Inputs
import ViveProofs.Optimization.Naming.Availability.Report
import ViveProofs.Optimization.Naming.Availability.Effects
import ViveProofs.Optimization.Naming.Action

/-! Declared input and output states interpret the effective SSA definitions at a call. -/
namespace ViveProofs.Optimization.Naming.Availability
open Vive.Core SSA SSA.Builder
open Vive.Core.Typing
namespace Calls

theorem certify {g : Env} (types : HasOperands g (.call name ts args ws)) (duties : Obligations g f (.call name ts args ws))
    (need : Needs f (.call name ts args ws)) (size : f.size = g.slots.size) (layout : g.slots.size = d.slots.length)
    (bound : Bound calls g) (visit : ProcFlow.Visited code pc)
    (hit : code[(pc:Nat)]? = some (.step (.call name ts args ws) y n)) :
    ReadsOf (cfg d code calls).effects[pc]! (mark f) ∧ ∀ ok,
      Dynamic.Advances (cfg d code calls) (labels g code) pc (side ok) (mark f) (mark (result g f (.call name ts args ws) ok)) := by
  obtain ⟨q,target,uses⟩ := duties
  have current := actuals uses
  obtain ⟨_,found,length_⟩ := (ViveProofs.Typing.Producer.applicable_shape types.1).2
  rw [target] at found
  cases found
  have inside : ∀ i ∈ args, i < f.size := fun _ m => size ▸ Check.Flow.Arguments.bound types m
  obtain ⟨formals,law⟩ := bound _ _ target
  constructor
  · rw [effect_at visit hit]
    exact required formals length_ current need
  intro ok
  rw [result_call target]
  have inventory : Report pc q args ok f (callFrame g f q args ok) (Naming.changes (cfg d code calls).effects[pc]! (side ok)) := by
    rw [effect_at visit hit]
    exact report formals length_ law inside
  constructor
  · intro i v pick
    obtain ⟨s,mem,eq⟩ := inventory.items _ _ pick.1
    have hi := inside _ (List.of_mem_zip mem).1
    have winner := selected (by omega) hit rfl pick
    have value := Definition.value.inj eq
    cases status : q.liveOnExit ok s <;> simp [key,status] at value
    · subst v; exact inventory.absent i winner
    rw [value,labelAt hit target]
    exact called current hi mem
  · intro i j mem
    obtain ⟨_,_,eq⟩ := inventory.items _ _ mem
    contradiction
  intro i keeps
  apply inventory.idle
  apply Keeps.lookup
  intro v mem
  obtain ⟨_,m,_⟩ := inventory.items _ _ mem
  have hi := inside _ (List.of_mem_zip m).1
  exact keeps (by rw [Availability.width]; omega) _ mem

end Calls

end ViveProofs.Optimization.Naming.Availability
