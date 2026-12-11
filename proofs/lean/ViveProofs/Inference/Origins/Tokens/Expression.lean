-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Reference
import ViveProofs.Inference.Origins.Tokens.Pattern

/-! Ordinary primary terms, suffix chains and infix expressions preserve the lexical tokens of all nested names. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser

private theorem initial (f : Children child) (b : Emits Body body) (w : String) : Emits Term (Initial child body w) := by
  intro _ _ _ h _ ctx
  unfold Initial at h
  split at h
  all_goals try contradiction
  all_goals try solve
    | obtain ⟨_,read,rfl⟩ := h
      obtain ⟨next,valid⟩ := f 12 read ctx.step
      first | exact ⟨next,.unary valid⟩ | exact ⟨next,.awaitTask valid⟩
    | obtain ⟨rfl,rfl⟩ := h
      exact ⟨ctx.step,.boolean⟩
  · obtain ⟨_,_,test,_,_,_,yes,_,_,no,rfl⟩ := h
    obtain ⟨u,c⟩ := f 1 test ctx.step
    obtain ⟨v,l⟩ := f 1 yes u.step
    obtain ⟨end_,r⟩ := f 1 no v.step
    exact ⟨end_,.matchValue c (by simp [Held]) (by simp [l,r])⟩
  · exact matched f h ctx
  · obtain ⟨_,_,read,rfl⟩ := h
    obtain ⟨next,valid⟩ := b read ctx.step.step
    exact ⟨next,.spawn valid⟩
  · obtain ⟨_,read,_,rfl⟩ := h
    obtain ⟨next,valid⟩ := f 1 read ctx.step
    exact ⟨next.step,valid⟩
  · split at h
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨ctx.step,.reference ctx.member⟩
    · split at h
      · obtain ⟨_,_,rfl,rfl⟩ := h
        exact ⟨ctx.step,.literal⟩
      · exact reference f h ctx

private theorem value (f : Children child) (b : Emits Body body) : Emits Term (LexicalTerm child body) := by
  rintro _ _ _ ⟨_,e,_,take,rest⟩ _ ctx
  obtain ⟨next,valid⟩ := initial f b _ take ctx
  exact suffix f rest next valid

private theorem grouped (f : Emits Term term) (h : Infix.Grouping rank term s m x t) (ctx : Input ts s) :
    Input ts t ∧ Term ts x := by
  induction h with
  | term read => exact f read ctx
  | binary _ _ _ _ _ _ a b =>
    obtain ⟨next,left⟩ := a ctx
    obtain ⟨end_,right⟩ := b next.step
    exact ⟨end_,.binary left right⟩

theorem phrase (b : Emits Body body) : Children (Phrase false body) := by
  intro m s e t tree
  induction tree with
  | node child _ layer ih =>
    have f : Children child := fun m _ _ _ h => ih m _ _ _ h
    obtain ⟨_,part,_,_⟩ := layer
    intro _ ctx
    exact grouped (value f b) part ctx

end ViveProofs.Inference.Origins.Tokens
