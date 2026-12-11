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
open ViveProofs.Parser.Declarations (completeBodies MoreNames ParamGroup Parameters Commas Parens Procedure Definition Call Nominal)

private theorem moreNames (h : MoreNames s ns t) (ctx : Input ts s) : Held ts ns := by
  induction h with
  | stop => simp [Held]
  | next _ name _ ih =>
    cases name with | token id => exact (ih ctx.step).add (ctx.named id)

private theorem formal (h : ParamGroup pub s ps t) (ctx : Input ts s) : Held ts (ps.toList.map ParamDecl.name) := by
  cases h with
  | inferred access name more | explicit access name more =>
    have here := ctx.next access.span
    simpa [Function.comp_def] using (moreNames more here.step).add (here.named name)

private theorem tail_params (h : Commas (ParamGroup pub) s xs t) (ctx : Input ts s) :
    ∀ ps ∈ xs, Held ts (ps.toList.map ParamDecl.name) := by
  induction h with
  | stop => simp
  | more _ a _ ih => exact List.forall_mem_cons.mpr ⟨formal a ctx.step,ih (ctx.step.next a.span)⟩

private theorem groups (h : Parens (ParamGroup pub) s xs t) (ctx : Input ts s) :
    ∀ ps ∈ xs, Held ts (ps.toList.map ParamDecl.name) := by
  cases h with
  | empty => simp
  | items _ _ token_ _ =>
    cases token_ with
    | first x xs => exact List.forall_mem_cons.mpr ⟨formal x ctx.step,tail_params xs (ctx.step.next x.span)⟩

private theorem params (h : Parameters pub s ps t) (ctx : Input ts s) : Held ts (ps.toList.map ParamDecl.name) := by
  obtain ⟨read⟩ := h
  intro tok mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨xs,hxs,hp⟩ := Array.mem_flatten.mp (Array.mem_toList.mp hp)
  exact groups read ctx xs (Array.mem_toList.mpr hxs) _ (List.mem_map.mpr ⟨p,Array.mem_toList.mpr hp,rfl⟩)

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
    exact (authored form ctx).2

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
