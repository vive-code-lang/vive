-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Source
import Vive.Core.Check.ProviderOrigin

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
  simp only [Admission.expandInput,Admission.initialFrame,Bool.false_eq_true,↓reduceIte] at made
  cases bm : d.byteMap <;> simp only [bm] at made
  · change Check.atSource _ (ValueInputs.expand _) = .ok _ at made
    apply value _ (Check.atSource_ok made)
    exact good
  · rename_i spec
    split at made
    · cases made; exact good
    · cases made; exact .inl (mapped spec (name:=d.name) (origin:=d.origin) (loc:=d.location) (priv:=d.isPrivate))

theorem bare (ok : ∀ d ∈ xs, Bare d) (origin : Check.WorkerOrigin xs q) : Bare q := by
  cases origin with
  | adapter leaf _ => exact .inl leaf
  | rewrite d mem same width =>
    rcases ok _ mem with ordinary|⟨empty,method⟩
    · rw [same];exact .inl ordinary
    have leaves : q.body = #[] := by simp [empty] at width; exact width
    rw [same]
    exact .inr ⟨leaves,method⟩

theorem parallel (input : Parsed p) (done : Check.parallelProviders p hs = .ok q) : Parsed q :=
  fun _ member => bare input (Check.parallel_origins done _ member).2

end ViveProofs.Packages.Codec.Issued
