-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Scope
import ViveProofs.Inference.Bodies.Replacements.Put

/-! Branch and loop scans restore the outer lexical names.
    Each inner derivation remains valid in every interpretation
    supported by the completed scan. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

theorem branches (form : Term plan.allowed e) (yes : Block plan ys) (no : Block plan ns) :
    Step plan (.branch e ys ns) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | branch test left right =>
    let one := (asType q e boolTy).2
    let two := enclosed ys i one
    let z := enclosed ns i two
    have s := against_type ctx.toStart form test
    have p := s.trace ctx.toStart
    obtain ⟨_,m,at_⟩ := p.build
    have first := ctx.next p.progress m at_
    obtain ⟨a,a_eq⟩ := enters yes first.toStart first.inner left
    obtain ⟨_,k,after⟩ := a.build
    have second := first.next a.progress k after
    obtain ⟨b,b_eq⟩ := enters no second.toStart second.inner right
    change Trace plan q z σ _ (StepLaw plan q z _ _ c i _ _)
    refine (p.then m (a.then k b)).congr ?_
    rintro τ ⟨⟨⟨_,_,t⟩,eq⟩,⟨_,_,_,l⟩,⟨_,_,_,r⟩⟩
    rw [eq] at t
    rw [s.same] at l
    rw [a_eq,s.same] at r
    unfold StepLaw property
    have end_ : view z = view q := b_eq.trans (a_eq.trans s.same)
    rw [end_]
    exact ⟨_,_,.branch t l r⟩

theorem loop (form : Term plan.allowed e) (go : Block plan xs) : Step plan (.loop e xs) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | loop test body =>
    let one := (asType q e boolTy).2
    let z := enclosed xs i one
    have s := against_type ctx.deeper.toStart form test
    have a := s.trace ctx.toStart
    obtain ⟨_,m,after⟩ := a.build
    have first := ctx.next a.progress m after
    obtain ⟨b,b_eq⟩ := enters go first.toStart first.deeper.inner body
    change Trace plan q z σ _ (StepLaw plan q z _ _ c i _ _)
    refine (a.then m b).congr ?_
    rintro τ ⟨⟨⟨_,_,t⟩,eq⟩,_,_,_,h⟩
    rw [eq] at t
    rw [s.same] at h
    unfold StepLaw property
    have end_ : view z = view q := b_eq.trans s.same
    rw [end_]
    exact ⟨_,_,.loop t h⟩

end ViveProofs.Inference.Bodies.Replacements
