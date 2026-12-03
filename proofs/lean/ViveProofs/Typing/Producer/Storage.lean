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

def direct (op : Op) := standard op || restoresOctets op

theorem direct_eq (r : ReadMap) (op : Op) : direct (r.operation op) = direct op := by
  simp only [direct,standard_eq,restore]

theorem direct_reads (r : ReadMap) (one : direct op) (home : ticket (r.operation op) → r.slot = id)
    (s : Ready f r.slot) (w : Ready f r.word)
    (flat : Unplaced c) (roots : Typing.Plain.Unbound g) (reuse : Reuse c g) (width : f.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : HasOperands g (r.operation op))
    (guards : Guarded g (r.operation op)) (apart : Separates g f (r.operation op))
    (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) : Reads g f (r.operation op) := by
  rcases Bool.or_eq_true_iff.mp one with ordinary | restore_
  · exact primitive_reads r ordinary home s w flat roots reuse width ty types guards apart ok
  unfold restoresOctets at restore_
  split at restore_ <;> first | contradiction | exact returned ok r s apart

end ViveProofs.Typing.Producer.Allocated
