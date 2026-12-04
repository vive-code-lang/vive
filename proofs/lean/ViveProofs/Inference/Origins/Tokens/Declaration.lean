-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Pair
import ViveProofs.Inference.Origins.Tokens.Control
import ViveProofs.Inference.Origins.Synthetic

/-! An indexed variable and its declaring token are both present in the lexer stream of the original parsed module. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser
open ViveProofs.Parser.Declarations (completeBodies Parameter Commas Parens Procedure Definition Call Nominal)

private theorem formal (h : Parameter pub s x t) (ctx : Input ts s) : Present ts x.name := by
  cases h with
  | inferred access name => exact (ctx.next access.span).named name
  | explicit access name => exact (ctx.next access.span).named name

private theorem tail_params (h : Commas (Parameter pub) s xs t) (ctx : Input ts s) : Held ts (xs.map ParamDecl.name) := by
  induction h with
  | stop => simp [Held]
  | more _ a _ ih => exact (ih (ctx.step.next a.span)).add (formal a ctx.step)

private theorem params (h : Parens (Parameter pub) s xs t) (ctx : Input ts s) : Held ts (xs.map ParamDecl.name) := by
  cases h with
  | empty => simp [Held]
  | items _ _ token_ _ =>
    cases token_ with | first x xs => exact (tail_params xs (ctx.step.next x.span)).add (formal x ctx.step)

private theorem declared (h : Declarations.Signature pub role bs s fn t) (ctx : Input ts s) : Form ts fn := by
  cases h with
  | declared ps =>
    refine ⟨params ps ctx,?_⟩
    intro _ e;cases e

private theorem definition (h : Definition completeBodies fn s out t) (ctx : Input ts s) (decl : Form ts fn) : Form ts out := by
  cases h with
  | terminator => exact decl
  | provider =>
    refine ⟨decl.1,?_⟩
    intro _ eq; cases eq
  | statements _ _ form =>
    refine ⟨decl.1,?_⟩
    intro _ eq;cases eq
    exact (block_ form ctx).2

private theorem procedure (read : Procedure completeBodies pub role s fn t) (ctx : Input ts s) : Form ts fn := by
  obtain ⟨_,binders,_,sig,body⟩ := read
  have next := ctx.next binders.span
  exact definition body (next.next sig.span) (declared sig next)

private theorem retained (h : Declarations.Retained pos s f t) : Form ts f := by
  rw [h.2]
  simp [Form,written,Held]

private theorem callable (read : Call completeBodies pub pos role s fn t) (ctx : Input ts s) : Form ts fn := by
  cases read with
  | redirect _ h =>
    cases h with
    | operation _ _ _ _ op => exact retained op
    | forwarding => simp [Form,written,Held]
  | lexical _ _ _ h =>
    cases h with | body _ _ _ _ op => exact retained op
  | value proc => exact procedure proc ctx

private theorem nominal (h : Nominal tag s (.function f) t) : False := by cases h <;> rename_i read <;> cases read

theorem item_pair (h : Declarations.Item completeBodies file_ role s d t) (ctx : Input ts s) (e : Edge d k tok) :
    Pair ts k tok := by
  have raw := e
  obtain ⟨_,_,fn,val,edge⟩ := e
  obtain ⟨vis,read⟩ := h
  cases read with
  | nominal _ _ packet =>
    simp only [Vive.Surface.Parser.located] at val
    rw [val] at packet
    exact (nominal packet).elim
  | projection _ h => cases h;cases val
  | callable _ _ read =>
    cases DeclValue.function.inj val
    exact (callable read (ctx.next vis.span).step).pair edge
  | implementation _ h => cases h;cases val
  | frame _ h =>
    cases h
    exact ((frame_header ..).no_edge raw).elim

theorem document_pair (h : Modules.Document label text file m frame) (mem : d ∈ m.declarations) (edge : Edge d k token_) :
    ∃ ts, Grammar.Lexer.ParserInput label text true ts ∧ Pair ts k token_ := by
  obtain ⟨_,_,_,src,span,form⟩ := h.member mem
  exact ⟨_,src,item_pair form ((Input.start src).next span) edge⟩

end ViveProofs.Inference.Origins.Tokens
