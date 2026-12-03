-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient
import ViveProofs.Parser.Ambient.Forms

/-! An ambient call has one output by default. Only native calls admit
    bracketed expressions, and two or more outputs form a group. -/
namespace ViveProofs.Parser.Ambient
open Vive.Core (ExpressionPolicy AmbientOp)
open Vive.IEEE (Precision)
open Vive.Source.Ambient (formulaCall)

inductive Call (p : Precision) : ExpressionPolicy → List String → AmbientOp → Prop
  | one (h : Forms p words (policy == .nativeCall) x []) : Call p policy words (.expressionCall p x policy)
  | group (h : Forms p words true x (y::ys)) : Call p .nativeCall words (.expressionGroup p x y ys)

private theorem multiple (h : Forms p words (policy == ExpressionPolicy.nativeCall) x (y::ys)) :
    policy = .nativeCall := by
  cases policy <;> first | rfl | exact False.elim (List.cons_ne_nil _ _ h.single)

theorem call_iff : formulaCall p policy words = .ok op ↔ Call p policy words op := by
  simp only [formulaCall,CoreSyntax.Header.bind_iff,Prod.exists,forms_iff,result_pure]
  constructor
  · rintro ⟨x,rest,forms,eq⟩
    cases rest with
    | nil => cases eq; exact .one forms
    | cons y ys =>
      have hit := multiple forms
      subst policy
      cases eq
      exact .group forms
  · intro h
    cases h with
    | one h => exact ⟨_,[],h,rfl⟩
    | group h => exact ⟨_,_,h,rfl⟩

end ViveProofs.Parser.Ambient
