-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Source
import Vive.Core.Result.Lists

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Result

private theorem staged_leaf (made : StagedResults.expand d = .ok r) : r.nativeLeaf = d.nativeLeaf := by
  simp only [StagedResults.expand,pure_bind] at made
  repeat' first | split at made | contradiction | obtain ⟨_,_,made⟩ := bind_ok made
  all_goals cases made; rfl

private theorem staged (good : Bare d) (made : StagedResults.expand d = .ok r) : Bare r := by
  rcases good with ordinary | empty
  · exact .inl ((staged_leaf made).trans ordinary)
  · simp [StagedResults.expand,empty.1,pure,Except.pure] at made
    cases made; exact .inr empty

private theorem copied (made : ValueInputs.copyInputs d names = .ok r) : r.nativeLeaf = d.nativeLeaf := by
  obtain ⟨_,_,last⟩ := bind_ok made
  cases last; rfl

private theorem value (good : Bare d) (made : ValueInputs.expand d = .ok r) : Bare r := by
  unfold ValueInputs.expand at made
  obtain ⟨q,decl,more⟩ := bind_ok made
  have first := staged good decl
  by_cases empty : q.valueInputs.isEmpty
  · simp only [empty,↓reduceIte] at more
    cases more; exact first
  simp only [if_neg empty,pure_bind] at more
  cases at_ : q.nativeLeaf
  · simp only [at_,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure_bind] at more
    split at more
    · contradiction
    · exact .inl ((copied more).trans at_)
  · simp [at_,throw] at more; contradiction

private theorem mapped (spec : MapSpec) : (spec.elaborate name origin loc priv).nativeLeaf = none := by
  simp [MapSpec.elaborate,MapSpec.procedure,Id.run]

theorem expanded (good : Bare d) (made : Admission.expandInput false d = .ok r) : Bare r := by
  simp only [Admission.expandInput,Bool.false_eq_true,↓reduceIte] at made
  cases bm : d.byteMap <;> simp only [bm] at made
  · change Check.atSource _ (ValueInputs.expand _) = .ok _ at made
    apply value _ (Check.atSource_ok made)
    exact good
  · rename_i spec
    split at made
    · cases made; exact good
    · cases made; exact .inl (mapped spec (name:=d.name) (origin:=d.origin) (loc:=d.location) (priv:=d.isPrivate))

private def All (ds : List Proc) := ∀ d ∈ ds, Bare d
private theorem pushed (h : All (xs : Array Proc).toList) (ok : Bare d) : All (xs.push d).toList := by
  unfold All; rw [Array.push_toList,List.forall_mem_append]; exact ⟨h,by simpa⟩

private abbrev Names := Std.HashMap (String × String) String
private def Workers (s : MProd (Array Line) (MProd Names (Array Proc))) := All s.2.2.toList
private def Joined (s : MProd Names (MProd (Array Proc) (Array Proc))) := All s.2.1.toList ∧ All s.2.2.toList

theorem parallel (input : Parsed p) (done : Check.parallelProviders p hs = .ok q) : Parsed q := by
  simp only [Check.parallelProviders,pure_bind] at done
  split at done <;> try {cases done; exact input}
  split at done <;> try {cases done; exact input}
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨⟨_,old,extra⟩,loop,done⟩ := bind_ok done
  cases done
  change All (old ++ extra).toList
  rw [Array.toList_append]
  unfold All
  rw [List.forall_mem_append]
  apply forIn_inv loop Joined (by simp [Joined,All])
  intro d hit st out inv step
  split at step
  · cases step
    exact ⟨pushed inv.1 (input d hit),inv.2⟩
  rename_i active
  have plain : d.nativeLeaf = none := by
    rcases input d hit with yes|empty
    · exact yes
    · simp [empty.1] at active
  obtain ⟨⟨_,_,_⟩,body,step⟩ := bind_ok step
  cases step
  refine ⟨pushed inv.1 (.inl plain),?_⟩
  rw [Std.Range.forIn_eq_forIn_range'] at body
  apply forIn_inv body Workers inv.2
  intro pc _ st out inv step
  split at step <;> try {cases step; exact inv}
  split at step <;> try {cases step; exact inv}
  split at step <;> try {cases step; exact inv}
  obtain ⟨⟨_,_,_⟩,body,step⟩ := bind_ok step
  cases step
  apply forIn_inv body Workers inv
  intro n _ st out inv step
  repeat' split at step
  all_goals cases step; first | exact inv | exact pushed inv (.inl rfl)

end ViveProofs.Packages.Codec.Issued
