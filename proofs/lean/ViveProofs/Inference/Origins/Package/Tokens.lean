-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Binding
import ViveProofs.Inference.Origins.Tokens.Exact
import ViveProofs.Effects.Package.Manifest.Origin

/-! An implementation’s local binders and their uses occur at exact identifier tokens of the parsed member. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open Tokens (Input Pair Present Held)
open ViveProofs.Parser
open ViveProofs.Parser.Declarations (Item completeBodies Commas Name Parens)
open Grammar.Lexer (LocatedStream)
open Effects.Package.Manifest (Read)

private theorem name (h : Name s x v) (ctx : Input ts s) : Present ts x := by
  cases h with | token ok => exact ctx.named ok

private theorem tail (h : Commas Name s xs v) (ctx : Input ts s) : Held ts xs := by
  induction h with
  | stop => simp [Held]
  | more _ t _ ih => exact (ih (ctx.step.next t.span)).add (name t ctx.step)

private theorem params (h : Parens Name s xs v) (ctx : Input ts s) : Held ts xs := by
  cases h with
  | empty => simp [Held]
  | items _ _ args _ =>
    cases args with | first x xs => exact (tail xs (ctx.step.next x.span)).add (name x ctx.step)

private theorem nominal (h : Declarations.Nominal tag s (.implements ps b) v) : False := by
  cases h <;> rename_i src <;> cases src

theorem item_pair (h : Item completeBodies file role s d v) (ctx : Input ts s) (e : Binds d k t) :
    Pair ts k t := by
  rcases e with std|⟨ps,body,decl,edge⟩
  · exact Tokens.item_pair h ctx std
  obtain ⟨vis,read⟩ := h
  cases read with
  | nominal _ _ packet =>
    simp only [Vive.Surface.Parser.located] at decl
    rw [decl] at packet
    exact (nominal packet).elim
  | projection _ h => cases h; cases decl
  | callable _ _ read => cases decl
  | frame _ h => cases h;cases decl
  | implementation _ h =>
    cases h with
    | defined _ n args code =>
      cases decl
      have ctx := (ctx.next vis.span).step.next n.span
      have formals := params args ctx
      rcases edge with ⟨seen,rfl⟩|path
      · exact (formals _ (Array.mem_toList.mpr seen)).self
      · exact Tokens.block_pair path (Tokens.block_ code (ctx.next (args.span (fun p => p.span)))).2.list
          (fun _ m => formals _ (List.mem_reverse.mp m))

end Package

end ViveProofs.Inference.Origins
