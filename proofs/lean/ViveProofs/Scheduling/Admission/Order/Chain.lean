-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Advance

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Vive.Compiler.Correspondence.Tasks.History (Stamp Visit Portion)
variable {plan : Plan p}

theorem transition (h : Visit p addr t e u) (states : Bounded plan n t) : Move plan n u (ballot e) := by
  induction h generalizing n with
  | direct h =>
    cases h with
    | frame ok =>
      cases states with | active cur => exact frame cur ok
    | merge =>
      cases states with
      | joining parent => exact ⟨True.intro,.active ((parent _ _).widen n)⟩
    | idle | faultL | faultR => exact ⟨True.intro,.done⟩
  | left _ ih =>
    cases states with
    | joining parent left right =>
      obtain ⟨eligible_,next_⟩ := ih left
      exact ⟨eligible_,.joining parent next_ right⟩
  | right _ ih =>
    cases states with
    | joining parent left right =>
      obtain ⟨eligible_,next_⟩ := ih right
      rw [eligible_.empty] at next_ ⊢
      exact ⟨True.intro,.joining parent left next_⟩

/-- Actual decisions have strictly decreasing ranks and end at
    the first denial. Intervening steps and worker waits do not
    spend any of the remaining gate budget. -/
inductive Chain (plan : Plan p) : Nat → List Vote → Prop where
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

def decisions (log : List Stamp) := log.filterMap ballot

theorem collect (run : Portion p path t log u) (state : Bounded plan n t) : Chain plan n (decisions log) := by
  induction run generalizing n with
  | nil => exact .empty
  | @cons _ mark _ _ _ step rest ih =>
    obtain ⟨use_,state⟩ := transition step state
    have next := ih state
    cases b : ballot mark with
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
