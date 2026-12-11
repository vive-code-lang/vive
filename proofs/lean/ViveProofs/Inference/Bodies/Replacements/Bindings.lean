-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Put

/-! A binding records its witness type under the new name.
    A return uses the signature's result slot. The whole
    source derivation can be recovered in every assignment
    satisfying the resulting per-procedure equations. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot probe)
open Discovery (initialized next)

theorem transfer : Step plan (.transfer t) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | transfer h => exact Trace.refl ctx.toStart (fun _ _ => ⟨_,_,.transfer h⟩)

theorem returns (form : Term plan.allowed e) : Step plan (.ret site (some e)) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | ret value =>
    let pair := probe e (some i) true q
    have p := against_slot ctx.toStart form value ctx.bound ctx.result true
    have h := p.trace ctx.toStart
    change Trace plan q pair.2 σ _ (StepLaw plan q pair.2 _ _ c i _ true)
    refine h.congr ?_
    rintro τ ⟨⟨_,_,val⟩,eq⟩
    rw [←eq] at val
    unfold StepLaw property
    rw [p.same]
    exact ⟨_,_,.ret val⟩

theorem binding (form : Term plan.allowed e) : Step plan (.bind n ann e) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | binding value note fresh_ =>
    let pair := initialized e ann q
    have h := annotated ctx.toStart form value (ctx.env ▸ note)
    have p := h.put ctx.toStart n false
    change Trace plan q (put n pair) σ _ (StepLaw plan q (put n pair) _ _ c i _ false)
    refine p.congr ?_
    rintro τ ⟨⟨_,_,s⟩,m⟩
    have n_ := Declarations.accept (ctx.env ▸ note) m
    unfold StepLaw property
    rw [h.put_view]
    exact ⟨_,_,.binding s (ctx.env.symm ▸ n_) fresh_⟩

end ViveProofs.Inference.Bodies.Replacements
