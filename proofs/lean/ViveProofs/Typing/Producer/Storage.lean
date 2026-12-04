-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Homes

/-! Storage operations whose operand rules depend on the prior
    contents of a destination. -/
namespace ViveProofs.Typing.Producer.Allocated
open Vive.Core Vive.Core.Typing
open Check.Flow.AccessFacts

/-- A restoring instruction in the source walk holds the exact
    loan and observes a live lender. -/
theorem restoring (ok : Check.transfer c pc held f (.returnOctets v root edit) = .ok out) :
    f[v]! = .borrowed root ∧ Present f root true := by
  simp only [Check.transfer] at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  rename_i valid
  obtain ⟨_,read,_⟩ := Result.bind_ok ok
  exact ⟨eq_of_beq valid,required read⟩

private theorem occupied (h : Present f i true) : Holds f i true := by
  by_cases hi : i < f.size
  · exact (holds_iff hi).mpr h
  unfold Present at h
  rw [getElem!_def,getElem?_neg f i hi] at h
  contradiction

private theorem Ready.holds (map_ : Ready f r) (src : Present f i true) : Holds f (r i) true :=
  occupied ((map_ i).elim (fun eq => by rw [eq]; exact src) id)

private theorem loan_reads (view : Holds f v true) (lender : Holds f root true)
    (apart : Separates g f (.returnOctets v root edit)) : Reads g f (.returnOctets v root edit) := by
  refine ⟨?_,?_,apart,trivial⟩
  · cases edit <;> change ∀ i ∈ ([] : List Nat), _ <;> simp
  intro arg member
  cases edit <;> rcases List.mem_cons.mp member with rfl | member
  all_goals
    try cases List.mem_singleton.mp member
    constructor
    · first | exact lender | exact view
    simp [writeRoots,loanSource]

theorem returned (ok : Check.transfer c pc held f (.returnOctets v root edit) = .ok out) (r : ReadMap)
    (slots : Ready f r.slot) (apart : Separates g f (r.operation (.returnOctets v root edit))) :
    Reads g f (r.operation (.returnOctets v root edit)) := by
  obtain ⟨here,live⟩ := restoring ok
  have got : Present f v true := by unfold Present; rw [here]; rfl
  cases edit
  · exact loan_reads (slots.holds got) (slots.holds live) apart
  exact loan_reads (slots.holds got) (occupied live) apart

private theorem pop_checked (which : popped op = some i) (fresh : Free f i) :
    Result.Ensures (fun _ => Queries c f op ∧ Present f i false)
      (Check.transfer c pc (SlotState.hasLoan f) f op) := by
  unfold popped at which
  split at which <;> try contradiction
  all_goals
    cases Option.some.inj which
    simp only [Check.transfer,bind_assoc,Result.ensures_bind,Result.ensures_pure]
    intros
    repeat' first
      | exact True.intro
      | exact fresh
      | exact required (by assumption)
      | exact .inr (required (by assumption))
      | exact unheld (by assumption)
      | exact word (by assumption)
      | apply And.intro

private theorem pop_bound (which : popped op = some i) (types : HasOperands g op) : i < g.slots.size := by
  apply types.2.1 (.write,i)
  unfold popped at which
  split at which <;> try contradiction
  all_goals cases Option.some.inj which; exact List.mem_cons_self

private theorem popped_duty (which : popped op = some i) (empty : Holds f i false) : Obligations g f op := by
  unfold popped at which
  split at which <;> try contradiction
  all_goals cases Option.some.inj which; exact empty

private theorem reverse_checked (available : Free f i) :
    Result.Ensures (fun _ => Queries c f (.reverseRange i start count))
      (Check.transfer c pc (SlotState.hasLoan f) f (.reverseRange i start count)) := by
  simp only [Check.transfer,bind_assoc,Result.ensures_bind,Result.ensures_pure]
  intros
  exact ⟨⟨⟨trivial,required (by assumption),available⟩,word (by assumption)⟩,word (by assumption)⟩

def direct (op : Op) := standard op || restoresOctets op || (mutable op).isSome

theorem direct_eq (r : ReadMap) (op : Op) : direct (r.operation op) = direct op := by
  simp only [direct,standard_eq,restore,mutable_eq]

theorem direct_reads (r : ReadMap) (one : direct op) (free : Unclaimed f op) (home : ticket (r.operation op) → r.slot = id)
    (s : Ready f r.slot) (w : Ready f r.word)
    (places : MatchesHomes c g) (roots : Backing c g op) (reuse : Reuse c g) (width : f.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : HasOperands g (r.operation op))
    (guards : Guarded g (r.operation op)) (apart : Separates g f (r.operation op))
    (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) : Reads g f (r.operation op) := by
  simp only [direct,Bool.or_eq_true] at one
  rcases one with (ordinary | restore_) | pop
  · exact primitive_reads r ordinary home s w places roots reuse width ty types guards apart ok
  · unfold restoresOctets at restore_
    split at restore_ <;> first | contradiction | exact returned (pc := pc) (held := SlotState.hasLoan f) ok r s apart
  obtain ⟨dst,at_⟩ := Option.isSome_iff_exists.mp pop
  have available := free dst at_
  unfold mutable at at_
  split at at_
  · rename_i i start count
    cases Option.some.inj at_
    have examined := reverse_checked (c:=c) (pc:=pc) (start:=start) (count:=count) available
    unfold Result.Ensures at examined
    exact mapped ok (examined _ ok) r s w trivial rfl (roots.sources r ok) reuse width ty types guards apart
  have pulled := (popped_eq r op).trans at_
  have bound := pop_bound pulled types
  have result := pop_checked (c:=c) (pc:=pc) at_ available
  unfold Result.Ensures at result
  obtain ⟨queries,empty⟩ := result _ ok
  have duty := popped_duty (g:=g) pulled ((holds_iff (width ▸ bound)).mpr empty)
  apply mapped ok queries r s w duty _ (roots.sources r ok) reuse width ty types guards apart
  unfold popped at at_
  split at at_ <;> first | contradiction | rfl

end ViveProofs.Typing.Producer.Allocated
