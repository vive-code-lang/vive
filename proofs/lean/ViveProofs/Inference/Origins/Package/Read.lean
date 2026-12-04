-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Tokens

/-! Each declaration in an acquired implementation belongs to the exact parsed token stream of the source file, in both strict and mixed modules. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open ViveProofs.Parser
open ViveProofs.Parser.Declarations (Item Items completeBodies parseModule_document_iff start recordCalls_span)
open ViveProofs.Parser.Modules (Context readModuleParts_iff)
open Grammar.Lexer (LocatedStream ParserInput)
open Effects.Package.Manifest (Read)
open Tokens (Input Exact)

def Element (file text : String) (decl : Decl) :=
  ∃ mode ts s e, LocatedStream mode (.atPosition 1 1) text.toList ts.toList ∧
    Input ts s ∧ Item completeBodies file .implementation s decl e

def AtMode (mode : Bool) (role : ModuleRole) (file text : String) (decl : Decl) :=
  ∃ ts s e, Grammar.Lexer.Scan mode file (.atPosition 1 1) text.toList (.ok ts.toList) ∧
    Input ts s ∧ Item completeBodies file role s decl e

def ElementAt (role : ModuleRole) (file text : String) (decl : Decl) :=
  ∃ mode, AtMode mode role file text decl

private theorem items (h : Items completeBodies file role s ds t) (ctx : Input ts s)
    (read : Context s) (mem : d ∈ ds) :
    ∃ i j, Input ts i ∧ Item completeBodies file role i d j := by
  induction h with
  | stop => cases mem
  | next _ x _ ih =>
    rcases List.mem_cons.mp mem with rfl | next
    · exact ⟨_,_,ctx,x⟩
    have span := x.completeSpan read.ordinary read.marked
    exact ih (ctx.next span) (read.next span) next

private theorem positions (h : ParserInput file text b ts) : ∃ mode, Grammar.Lexer.Scan mode file (.atPosition 1 1) text.toList (.ok ts.toList) := by
  rcases h with r|⟨_,r,_⟩ <;> exact ⟨_,r⟩

theorem parsed_item_at (ok : parseModule file text role = .ok m) (mem : d ∈ m.declarations) : ElementAt role file text d := by
  obtain ⟨ts,t,input,kw,name,semi,imports,decls,unique⟩ := parseModule_document_iff.mp ok
  rename_i n u v imps ds
  have span : Span (start file ts) (Declarations.recordCalls role imps v) :=
    (((Span.advance.trans name.span.1).trans .advance).trans imports.span).trans recordCalls_span
  obtain ⟨i,j,inc,raw⟩ := items decls ((Input.start input).next span) ((Context.ofInput input).next span) (Array.mem_toList.mpr mem)
  obtain ⟨mode,loc⟩ := positions input
  exact ⟨mode,ts,i,j,loc,inc,raw⟩

theorem mixed_item_at (ok : readModuleParts file text (some physical_) .implementation = .ok m)
    (mem : d ∈ m.values.declarations) : AtMode true .implementation file text d := by
  cases readModuleParts_iff.mp ok with
  | explicit_ => simp [Modules.interfaceOf] at mem
  | paired _ tokens form =>
    obtain ⟨_,_,span,item,_⟩ := form.member (Context.ofMixed tokens) mem
    have inc : Input _ (start file _) := ⟨rfl,mixed_terminal (Grammar.Lexer.lexMixed_ok_iff.mpr tokens),Declarations.start_plain⟩
    exact ⟨_,_,_,tokens,inc.next span,item⟩

theorem element_at (ok : Read true file physical_ text unit) (mem : d ∈ unit.declarations) : ElementAt .implementation file text d := by
  rcases ok with r | ⟨_,r⟩
  · exact parsed_item_at r mem
  · exact ⟨true,mixed_item_at r mem⟩

theorem element (ok : Read true file physical_ text unit) (mem : d ∈ unit.declarations) : Element file text d := by
  obtain ⟨mode,ts,s,e,lex,ctx,item⟩ := element_at ok mem
  exact ⟨mode,ts,s,e,lex.locations,ctx,item⟩

theorem Element.valid (h : Element file text d) : Admissible d := by
  obtain ⟨_,_,_,_,_,_,read⟩ := h
  exact parsed_item read

theorem Element.endpoints (h : Element file text d) (edge : Binds d k t) : Exact text k t := by
  obtain ⟨mode,ts,_,_,read,ctx,src⟩ := h
  obtain ⟨last,use,seen,loc,same⟩ := item_pair src ctx edge
  exact ⟨mode,use,seen.located read,last.located read,loc,same,last.2⟩

end Package

end ViveProofs.Inference.Origins
