-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Stream

/-! References and their selector operands retain the variable tokens of the original cursor. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser

private theorem argument (f : Children child) : Add (Items Term) (Argument child) := by
  intro _ _ _ _ row _ ctx prefix_
  cases row with
  | last value _ =>
    obtain ⟨next,ok⟩ := f 1 value ctx
    exact ⟨next,prefix_.push ok⟩
  | more value _ =>
    obtain ⟨next,ok⟩ := f 1 value ctx
    exact ⟨next.step,prefix_.push ok⟩

private theorem actuals (f : Children child) : Emits (Items Term) (Arguments child) := by
  intro _ _ _ args _ ctx
  cases args with
  | empty => exact ⟨ctx.step,Items.nil⟩
  | nonempty _ items _ =>
    obtain ⟨next,ok⟩ := loop_ (argument f) items ctx .nil
    exact ⟨next.step,ok⟩

private theorem fields (x : Term ts base) (xs : List Token) : Term ts (xs.foldl Expr.field base) := by
  induction xs generalizing base with
  | nil => exact x
  | cons _ _ ih => exact ih (.field x)

theorem reference (f : Children child) : Emits Term (Reference child) := by
  intro _ _ _ h _ ctx
  cases h with
  | fields root links _ =>
    rw [ctx.lexical]
    exact ⟨ctx.step.next links.span,fields (.name (ctx.named root)) _⟩
  | call _ links _ args =>
    obtain ⟨end_,ok⟩ := actuals f args ((ctx.step.next links.span).step.next (recording_span ..))
    exact ⟨end_,.call ok⟩

private theorem selector (f : Children child) : Add Term (Selector logical child) := by
  intro _ _ _ _ h _ ctx base
  cases h with
  | stop => exact ⟨ctx,base⟩
  | field => exact ⟨ctx.step.step,.field base⟩
  | whole => exact ⟨ctx.step.step.step,.window base .literal (.reference ctx.step.member)⟩
  | counted _ _ _ count _ =>
    obtain ⟨next,ok⟩ := f 1 count ctx.step.step
    exact ⟨next.step,.window base .literal ok⟩
  | index _ _ val _ =>
    obtain ⟨next,ok⟩ := f 1 val ctx.step
    exact ⟨next.step,.index base ok⟩
  | window _ _ lo _ hi _ =>
    obtain ⟨next,left⟩ := f 1 lo ctx.step
    obtain ⟨end_,right⟩ := f 1 hi next.step
    exact ⟨end_.step,.window base left right⟩

private theorem question : Add Term Question := by
  intro _ _ _ _ h _ ctx base
  cases h with
  | stop => exact ⟨ctx,base⟩
  | add => exact ⟨ctx.step,.propagate base⟩

theorem suffix (f : Children child) (v : Suffix logical child base s e t) (ctx : Input ts s) (src : Term ts base) :
    Input ts t ∧ Term ts e := by
  obtain ⟨_,_,sel,qs⟩ := v
  obtain ⟨next,ok⟩ := loop_ (selector f) sel ctx src
  exact loop_ question qs next ok

end ViveProofs.Inference.Origins.Tokens
