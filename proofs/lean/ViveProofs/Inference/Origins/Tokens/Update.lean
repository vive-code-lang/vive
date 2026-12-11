-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Pattern

/-! Named updates retain the exact binding token, operand terms and pattern names read at their cursor. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser ViveProofs.Parser.Commands

structure Reader (p : Parts) : Prop where
  term : Emits Term p.value
  body : Emits Body p.body
  stmt : Emits Action p.stmt

theorem Reader.branch (r : Reader p) : Emits Body p.branch := by
  rintro _ _ _ (⟨_,body⟩ | ⟨_,_,st,rfl⟩) _ ctx
  · exact r.body body ctx
  · obtain ⟨v,valid⟩ := r.stmt st ctx
    exact ⟨v,Items.nil.push valid⟩

private theorem updated (lhs : Term ts a) (rhs : Term ts b) (op : Option Token) :
    Term ts (Vive.Surface.Parser.updated op a b) := by
  cases op
  · exact rhs
  · exact .binary lhs rhs

private theorem replacement (r : Reader p) (lhs : Term ts prior) (value : Replacement p prior s x t)
    (ctx : Input ts s) : Input ts t ∧ Term ts x := by
  cases value with
  | unit _ => exact ⟨ctx.step.step,.binary lhs .literal⟩
  | value op rhs =>
    obtain ⟨next,term⟩ := r.term rhs (ctx.next op.span)
    exact ⟨next,updated lhs term _⟩

private theorem update (r : Reader p) (h : Update p n s st t) (ctx : Input ts s) (name : Present ts n) :
    Input ts t ∧ Action ts st := by
  cases h with
  | store _ index _ _ rhs _ =>
    obtain ⟨u,pos⟩ := r.term index ctx.step
    obtain ⟨v,value⟩ := r.term rhs u.step.step
    exact ⟨v.step,.store name pos value⟩
  | field _ _ rhs _ =>
    obtain ⟨v,value⟩ := replacement r (.field (.name name)) rhs ctx.step.step
    exact ⟨v.step,.assignField name value⟩
  | outcome payload _ val _ tail =>
    obtain ⟨u,fields_⟩ := payloads payload ctx
    obtain ⟨v,value⟩ := r.term val u.step
    obtain ⟨w,body⟩ := r.branch tail v.step
    exact ⟨w,.patternBind fields_ value body⟩
  | annotated _ ty _ rhs _ =>
    obtain ⟨v,value⟩ := r.term rhs (ctx.step.next ty.span.1).step
    exact ⟨v.step,.bind name value⟩
  | bind _ rhs _ =>
    obtain ⟨v,value⟩ := r.term rhs ctx.step
    exact ⟨v.step,.bind name value⟩
  | assign rhs _ =>
    obtain ⟨v,value⟩ := replacement r (.name name) rhs ctx
    exact ⟨v.step,.assign name value⟩

theorem named_update (r : Reader p) : Emits Action (NamedUpdate p) := by
  rintro _ _ _ ⟨_,_,name,up⟩ _ ctx
  exact update r up ctx.step (ctx.named name)

private theorem field : Add (Items Present) FieldName := by
  intro _ _ _ _ h _ ctx prev
  cases h with
  | done => exact ⟨ctx,prev⟩
  | last _ name _ => exact ⟨ctx.step,prev.push (ctx.named name)⟩
  | more _ name _ => exact ⟨ctx.step.step,prev.push (ctx.named name)⟩

private theorem field_names : Emits Names FieldNames := by
  rintro _ _ _ ⟨name,_,rest⟩ _ ctx
  obtain ⟨u,valid⟩ := loop_ field rest ctx.step.step (Items.nil.push (ctx.named name))
  exact ⟨u,fun _ m => valid _ (Array.mem_toList.mp m)⟩

theorem unpack (r : Reader p) : Emits Action (Unpack p) := by
  rintro _ _ _ ⟨_,_,names,_,_,_,_,expr,_,rfl,rfl⟩ _ ctx
  obtain ⟨u,vars⟩ := field_names names ctx.step
  obtain ⟨v,value⟩ := r.term expr u.step.step
  exact ⟨v.step,.unpack vars value⟩

end ViveProofs.Inference.Origins.Tokens
