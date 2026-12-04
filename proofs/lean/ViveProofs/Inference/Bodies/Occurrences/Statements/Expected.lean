-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.State

/-! Reading an expression with a concrete expected
    type puts that type at its root in every model.
    Tests use the intrinsic Boolean contract. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)

theorem expected (form : Term allowed e) (ctx : Context allowed q) (plain : Ordinary q.env t)
    (ok : Parser.Reads (expectType e t) q v z) (m : Model z.store σ) :
    σ v = t ∧ ∃ p, Value (table q σ) e t p ∧ Wrote q z σ p := by
  obtain ⟨i,u,init,read⟩ := (reads_bind ..).mp ok
  obtain ⟨⟨_,move⟩,bound,anchor⟩ := fresh_type ctx.ready plain init
  have passage := Reader.given (reader form) (ctx.after move) bound read
  have val := (passage.expected m).trans (anchor σ (passage.retain m))
  obtain ⟨_,s,w⟩ := passage.paints σ m
  rw [table_eq move.same.signatures,val] at s
  exact ⟨val,_,s,(quiet init σ).enter w⟩

def holds (e : Expr) : Law := fun _ g _ => Value g e boolTy

theorem test (form : Term allowed e) (ctx : Context allowed q) (ok : Parser.Reads (Blocks.condition e) q u z) :
    Journey q z (holds e) := by
  refine ⟨tracks (Blocks.conditional form ctx) ok,?_⟩
  obtain ⟨v,_,read,done_⟩ := (reads_bind ..).mp ok
  cases done_
  exact fun σ m => (expected form ctx ctx.ready.boolean read m).2

end ViveProofs.Inference.Bodies.Occurrences.Statements
