-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.State

/-! Reading an expression with a concrete expected
    type puts that type at its root in every model.
    Tests use the intrinsic Boolean contract. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

theorem expected (form : Term plan.allowed e) (ctx : Conversions.Input plan q) (plain : Ordinary q.env t)
    (ok : Parser.Reads (expectType e t) q v z) (m : Model z.store σ) :
    σ v = t ∧ ∃ p, Value (withDomains plan.target (table q σ)) e t p ∧ Wrote q z σ p := by
  obtain ⟨i,u,init,read⟩ := (reads_bind ..).mp ok
  obtain ⟨⟨_,move⟩,bound,anchor⟩ := fresh_type ctx.ready plain init
  have passage := Reader.given (reader form) (ctx.after (Conversions.erased move)) bound read
  have val := (passage.expected m).trans (anchor σ (passage.retain m))
  obtain ⟨_,s,w⟩ := passage.paints σ m
  rw [table_eq move.same.signatures,val] at s
  exact ⟨val,_,s,(quiet init σ).enter w⟩

def holds (e : Expr) : Law := fun _ g _ => Value g e boolTy

theorem test (form : Term plan.allowed e) (ctx : Conversions.Input plan q) (ok : Parser.Reads (Blocks.condition e) q u z) :
    Journey plan q z (holds e) := by
  refine ⟨flow (Conversions.Scripts.conditional (Conversions.reads form) ctx) ok,?_⟩
  obtain ⟨v,_,read,done_⟩ := (reads_bind ..).mp ok
  cases done_
  exact fun σ m => (expected form ctx ctx.ready.boolean read m).2

end ViveProofs.Inference.Bodies.Occurrences.Statements
