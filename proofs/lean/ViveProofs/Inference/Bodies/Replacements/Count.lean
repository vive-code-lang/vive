-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Scope
import ViveProofs.Inference.Bodies.Replacements.Put

/-! A counted loop assigns its immutable index the type
    of the endpoint. The lexical frame prevents the index
    from escaping the loop. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (probe scan)

theorem count (form : Term plan.allowed e) (go : Block plan xs) : Step plan (.count n e xs) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | count endpoint body =>
    let pair := probe e none false q
    let z := (PrivateInputs.scan xs i (put n pair)).2
    have s := free ctx.toStart form endpoint
    have a := s.put ctx.deeper.inner.toStart n true
    obtain ⟨_,m,after⟩ := a.build
    have b := go (ctx.next a.progress m after) body
    have both := a.then m b
    have returned := both.restore ctx.toStart
    let done := outer q z
    have eq : outer pair.2 z = done := by
      unfold done outer
      have p : pair.2.locals = q.locals := s.read.locals
      rw [p]
    change Trace plan q (outer pair.2 z) σ _ (StepLaw plan q (outer pair.2 z) _ _ c i _ _)
    rw [eq]
    refine returned.congr ?_
    rintro τ ⟨⟨_,_,t⟩,_,_,h⟩
    rw [s.put_view] at h
    unfold StepLaw property
    have end_ : view done = view q := both.progress.view_outer
    rw [end_]
    exact ⟨_,_,.count t h⟩

end ViveProofs.Inference.Bodies.Replacements
