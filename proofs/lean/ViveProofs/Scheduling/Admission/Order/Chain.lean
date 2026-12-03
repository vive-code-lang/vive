-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Advance

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Vive.Compiler.Correspondence.Tasks.History (Stamp Visit Portion)
variable {plan : Plan p watch}

theorem transition (h : Visit p addr t e u) (states : Bounded plan n t) : Move plan n u (ballot e watch) := by
  induction h generalizing n with
  | direct h =>
    cases h with
    | frame ok =>
      cases states with | active cur => exact frame cur ok
    | merge =>
      cases states with
      | joining parent | right parent => exact ⟨True.intro,.active ((parent _ _).widen n)⟩
      | parked parent => exact ⟨True.intro,.active (parent _ _)⟩
    | idle | faultL | faultR => exact ⟨True.intro,.done⟩
  | left _ ih =>
    cases states with
    | joining parent left right =>
      obtain ⟨eligible_,next_⟩ := ih left
      exact ⟨eligible_,.joining parent next_ right⟩
    | parked parent left right | right parent left right =>
      obtain ⟨ok,next_⟩ := ih left
      rw [ok.empty] at next_ ⊢
      first | exact ⟨True.intro,.parked parent next_ right⟩ | exact ⟨True.intro,.right parent next_ right⟩
  | right _ ih =>
    cases states with
    | right parent left right =>
      obtain ⟨ok,next_⟩ := ih right
      exact ⟨ok,.right parent left next_⟩
    | parked parent left right | joining parent left right =>
      obtain ⟨ok,next_⟩ := ih right
      rw [ok.empty] at next_ ⊢
      first | exact ⟨True.intro,.parked parent left next_⟩ | exact ⟨True.intro,.joining parent left next_⟩

/-- Selected decisions have strictly decreasing ranks and end at
    the first denial. Intervening steps and worker waits do not
    spend any of the remaining gate budget. -/
inductive Chain (plan : Plan p watch) : Nat → List Vote → Prop where
  | empty : Chain plan n []
  | declined (ok : eligible plan n q) : Chain plan n [(q,false)]
  | issued (ok : eligible plan n q) (tail : Chain plan (height plan q - 1) votes) :
    Chain plan n ((q,true)::votes)

theorem Chain.zero (h : Chain plan 0 votes) : votes = [] := by
  cases h with
  | empty => rfl
  | declined ok | issued ok =>
    obtain ⟨_,_,pos,le⟩ := ok
    omega

def decisions (log : List Stamp) (watch : Watch := every) := log.filterMap (ballot · watch)

theorem collect (run : Portion p path t log u) (state : Bounded plan n t) : Chain plan n (decisions log watch) := by
  induction run generalizing n with
  | nil => exact .empty
  | @cons _ mark _ _ _ step rest ih =>
    obtain ⟨use_,state⟩ := transition step state
    have next := ih state
    cases b : ballot mark watch with
    | none =>
      simp only [decisions,List.filterMap_cons,b]
      simpa [b,remaining,decisions] using next
    | some pair =>
      obtain ⟨q,ok⟩ := pair
      simp only [decisions,List.filterMap_cons,b]
      simp only [b,remaining,valid] at next use_
      cases ok
      · have empty := Chain.zero next
        unfold decisions at empty
        rw [empty]
        exact .declined use_
      · exact .issued use_ next

end ViveProofs.Scheduling.Admission.Order
