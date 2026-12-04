-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Stream

/-! Located payload bindings and expressions in braced outcomes. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser

private theorem binder : Add (Items Present) Binder := by
  intro _ _ _ _ h _ ctx prev
  cases h with
  | done => exact ⟨ctx,prev⟩
  | more _ name => exact ⟨ctx.step.step,prev.push (ctx.step.named name)⟩

abbrev Names (ts : Array Token) (xs : Array Token) := Held ts xs.toList

theorem payloads : Emits Names Payloads := by
  intro _ _ _ h _ ctx
  cases h with
  | absent => exact ⟨ctx,by simp [Names,Held]⟩
  | names _ _ first rest _ =>
    have ok := Items.nil.push (ctx.step.named first)
    obtain ⟨next,names⟩ := loop_ binder rest ctx.step.step ok
    exact ⟨next.step,fun _ m => names _ (Array.mem_toList.mp m)⟩

private theorem item (f : Emits p r) : Add (Items p) (Item r) := by
  intro _ _ _ _ h _ ctx prev
  cases h with
  | done => exact ⟨ctx.step,prev⟩
  | add _ child =>
    obtain ⟨next,valid⟩ := f child ctx
    exact ⟨next,prev.push valid⟩

theorem braces (f : Emits p r) : Emits (Items p) (Braces r) := by
  intro _ _ _ h _ ctx
  exact loop_ (item f) h.2 ctx.step .nil

def Branch (p : Accepted α) (arm : ArmBody α) :=
  ∀ ⦃tag ns arrow s x t⦄, arm tag ns arrow s x t → ∀ {ts}, Names ts ns → Input ts s → Input ts t ∧ p ts x

private theorem arm_ (body : Branch p r) : Emits p (Arm r) := by
  rintro _ _ _ ⟨_,ns,_,names,_,row⟩ _ ctx
  obtain ⟨next,valid⟩ := payloads names ctx.step
  exact body row valid next.step

theorem arms (body : Branch p r) : Emits (Items p) (Arms r) := by
  intro _ _ _ h _ ctx
  exact braces (arm_ body) h.1 ctx

def Match (ts : Array Token) (r : MatchArm) := Names ts r.2.1 ∧ Term ts r.2.2.2

private theorem arm_expr (f : Children child) : Branch Match (ValueBody child) := by
  rintro _ _ _ _ _ _ ⟨_,_,expr,_,rfl,rfl⟩ _ names ctx
  obtain ⟨next,valid⟩ := f 1 expr ctx
  exact ⟨next.step,names,valid⟩

theorem matched (f : Children child) : Emits Term (MatchValue child) := by
  rintro _ _ _ ⟨_,_,_,expr,rows,rfl⟩ _ ctx
  obtain ⟨next,x⟩ := f 1 expr ctx.step
  obtain ⟨end_,cases_⟩ := arms (arm_expr f) rows next
  exact ⟨end_,.matchValue x (fun _ m => (cases_ _ m).1) (fun _ m => (cases_ _ m).2)⟩

end ViveProofs.Inference.Origins.Tokens
