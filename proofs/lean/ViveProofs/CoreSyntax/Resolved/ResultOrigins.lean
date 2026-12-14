-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Arguments
import ViveProofs.CoreSyntax.Resolved.Outputs

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Source (Signature)
open Vive.Frontend.Header (resultOrigins Resolve)

/-- Only an unannotated, vacant loan may acquire an exact origin. -/
def Completion (s : Slot) (o : Option (LoanOrigin String)) : Prop :=
  o ≠ s.origins → s.live = false ∧ s.origins = none ∧ s.ty.isLoanResult ∧
    ∃ name, o = some (.exact name ())

abbrev Completes (origin : Slot → Option (LoanOrigin String)) :=
  ∀ s, Completion s (origin s)

theorem physical_origins (physical : sig.logical = none) : resultOrigins sig args = args := by
  simp [resultOrigins,physical,Id.run]

theorem origin_map (sig : Signature) (args : List Slot) :
    ∃ origin, resultOrigins sig args = args.map (fun x => {x with origins := origin x}) ∧ Completes origin := by
  have same : ∃ origin, args = args.map (fun x => {x with origins := origin x}) ∧ Completes origin :=
    ⟨Slot.origins,by simp,fun _ ne => (ne rfl).elim⟩
  unfold resultOrigins
  split <;> try exact same
  dsimp only
  split <;> try exact same
  split <;> try exact same
  refine ⟨_,rfl,?_⟩
  intro x ne
  dsimp only at ne ⊢
  split at ne
  next h =>
    simp only [if_pos h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    obtain ⟨⟨live,absent⟩,loan⟩ := h
    refine ⟨live,absent,loan,?_⟩
    rw [absent] at ne
    obtain ⟨name,found⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨n,_,rfl⟩ := Option.map_eq_some.mp found
    exact ⟨n,found⟩
  next => exact (ne rfl).elim

def Formals (resolve : Resolve) (ps : List String) (loc : String) (s : Signature) (args : List Slot) :=
  ∃ raw, Arguments resolve ps loc s s.formals raw ∧ args = resultOrigins s raw

/-- Elaboration keeps the original argument at each position, including its
    binding, type, location and any explicit origin. -/
theorem Formals.atIndex {i : Nat} (h : Formals r ps loc s args) (at_ : s.formals[i]? = some x) :
    ∃ slot o, Argument r ps loc s x slot ∧ Completion slot o ∧ args[i]? = some {slot with origins := o} := by
  obtain ⟨raw,read,rfl⟩ := h
  obtain ⟨slot,found,ann⟩ := read.atIndex at_
  obtain ⟨origin,eq,add⟩ := origin_map s raw
  exact ⟨slot,origin slot,ann,add slot,by simp [eq,found]⟩

theorem Formals.physical (h : Formals r ps loc s args) (plain : s.logical = none) :
    Arguments r ps loc s s.formals args := by
  obtain ⟨raw,read,rfl⟩ := h
  rwa [physical_origins plain]

theorem origin_names (sig : Signature) (args : List Slot) :
    (resultOrigins sig args).map (·.name) = args.map (·.name) := by
  obtain ⟨_,eq,_⟩ := origin_map sig args
  rw [eq,List.map_map]
  rfl

theorem Formals.names (h : Formals r ps loc s args) :
    args.map (·.name) = s.formals.map (·.name) := by
  obtain ⟨raw,read,rfl⟩ := h
  rw [origin_names,read.names]

private theorem Occupied.complete (h : Occupied r ps k a live) (add : Completes f) :
    Occupied r ps k {a with origins := f a} live := by
  by_cases eq : f a = a.origins
  · simpa only [eq] using h
  obtain ⟨_,absent,_⟩ := add a eq
  cases k with
  | none => exact h
  | some ty =>
    by_cases vacant : ty = "vacant"
    · simpa [Occupied,vacant] using h
    simp only [Occupied, if_neg vacant, Declared] at h ⊢
    obtain ⟨yes,allow,text,origins,ann,resolved,no | same⟩ := h
    · exact ⟨yes,allow,text,origins,ann,resolved,Or.inl no⟩
    · exact ⟨yes,allow,text,origins,ann,resolved,Or.inl (same.symm.trans absent)⟩

private theorem Mentions.complete (h : Mentions r ps args ts slots) (add : Completes f) :
    Mentions r ps (args.map fun x => {x with origins := f x}) ts slots := by
  induction h with
  | nil => exact .nil
  | grant marker _ ih => exact .grant marker ih
  | slot plain specified once _ ih =>
    obtain ⟨k,a,t,found,occ⟩ := specified
    refine .slot plain ⟨k,_,t,?_,occ.complete add⟩ once ih
    simp only [List.find?_map,Function.comp_def,found]
    rfl

theorem Outputs.resolved (h : Outputs r ps args e result) :
    Outputs r ps (resultOrigins sig args) e result := by
  obtain ⟨_,eq,add⟩ := origin_map sig args
  obtain ⟨slots,rows,pub⟩ := h
  rw [eq]
  refine ⟨slots,rows.complete add,?_⟩
  simpa only [inherited,List.filter_map,List.map_map,Function.comp_def] using pub

end ViveProofs.CoreSyntax.Resolved
