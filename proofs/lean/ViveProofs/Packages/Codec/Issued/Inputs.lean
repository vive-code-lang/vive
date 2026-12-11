-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs.Origin
import ViveProofs.Packages.Codec.Issued.Source
import Vive.Core.Check.ProviderOrigin

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Result

private theorem value (good : Bare d) (made : ValueInputs.expand d = .ok r) : Bare r := by
  obtain ⟨_,stage,⟨_,rfl⟩|⟨leaf,copy⟩⟩ := ValueInputs.expansion made
  · cases StagedResults.origin stage with
    | unchanged => exact good
    | staged _ _ checked _ => exact .inl checked
  obtain ⟨_,_,_,rfl⟩ := ValueInputs.copy_origin copy
  exact .inl leaf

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
