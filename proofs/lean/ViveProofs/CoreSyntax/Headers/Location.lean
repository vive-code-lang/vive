-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Dimensions
import ViveProofs.CoreSyntax.Headers.Frame
import ViveProofs.Parser.Headers.Point
import ViveProofs.CoreSyntax.File.Fields

/-! The header collection uses the physical row and its lexical
    defaults, including dimension resolution and private overlays.
    Its published declaration points to the actual keyword in
    that row, measured in Unicode scalar columns. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (Line)
open Vive.Source.Headers (Context dimensionTokens)
open Vive.Source.Rows (all)
open Vive.Surface.Frame (TypeNames)
open Vive.Core.Result (bind_ok)
open Parser.Headers (Tokens Point Initial Keyword)

open Vive.Source.Headers (assemblyHeader assemblyPrefix)

theorem Dimensions.initial (h : Initial ts x) : Initial (dimensionTokens env ts) x := by
  have first {t : Vive.Surface.Token} (hit : ts[0]? = some t) : (dimensionTokens env ts)[0]? = some t :=
    Dimensions.before_start hit (by simp)
  rcases h with ⟨hit,no⟩ | ⟨pub,hit⟩
  · exact .inl ⟨first hit,no⟩
  obtain ⟨p,at_,word⟩ := Option.map_eq_some.mp pub
  refine .inr ⟨by simp [Parser.Headers.Direct.word,first at_,word],Dimensions.before_start hit ?_⟩
  intro j hi
  rw [show j = 0 by omega,getElem!_def,at_]
  simp [word]

private theorem first (initial : Initial ts x) :
    ∃ y, Initial (if assemblyPrefix ts then #[ts[0]!.toSite.token "fn"] ++ ts.extract 2 ts.size else ts) y ∧
      y.toSite = x.toSite ∧ (Keyword y → Keyword x) := by
  by_cases asm : assemblyPrefix ts
  · rw [if_pos asm]
    unfold assemblyPrefix at asm
    rcases initial with ⟨hit,_⟩ | ⟨pub,_⟩
    · have kind : Keyword x := by simp [hit] at asm; simp [Keyword,asm]
      obtain ⟨ok,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
      refine ⟨ts[0].toSite.token "fn",.inl ⟨?_,by change "fn" ≠ "pub"; decide⟩,rfl,fun _ => kind⟩
      simp [Array.getElem?_append,getElem!_pos ts 0 ok]
    · cases at_ : ts[0]? <;> simp_all [Parser.Headers.Direct.word]
  · rw [if_neg asm]
    exact ⟨x,initial,rfl,id⟩

private theorem retained {flag : Bool} (wrap : (if flag then assemblyHeader ts h else pure h) = .ok raw)
    (site : Point path file line text h.declaration.header) (has : h.declaration.procedure = some p) :
    Point path file line text raw.declaration.header ∧ raw.declaration.procedure = some p := by
  split at wrap
  · unfold assemblyHeader at wrap
    obtain ⟨_,_,ok⟩ := bind_ok wrap
    cases ok
    exact ⟨⟨site.file,site.number,site.spelling⟩,has⟩
  · cases wrap
    exact ⟨site,has⟩

private theorem boundHeader (s : Vive.Source.Headers.Scope) (d : Vive.Source.Declaration) :
    (s.bindProvider d).header = d.header := by
  simp only [Vive.Source.Headers.Scope.bindProvider, Id.run, pure]
  repeat' split
  all_goals rfl

theorem Read.point (h : Read ctx s r ov raw) (one : '\n' ∉ r.slice.toString.toList) :
    Point ctx.path ctx.file r.number r.slice.toString (renamed ctx s raw).declaration.header := by
  obtain ⟨ts,read,header⟩ := bind_ok h.1
  obtain ⟨tokens,lex,next_⟩ := bind_ok read
  cases next_
  obtain ⟨_,_,header⟩ := bind_ok header
  obtain ⟨h,reader,wrap⟩ := bind_ok header
  have parsed := Parser.Headers.parseTokens_iff.mp reader
  have scan := Grammar.Lexer.lexMixed_ok_iff.mp lex
  have same : ∀ x, Initial tokens x → Initial (if ctx.types.isEmpty then tokens else dimensionTokens ctx.types tokens) x := by
    intro x before
    split
    · exact before
    · exact Dimensions.initial before
  have origin := parsed.point scan one (fun x before => first (same x before))
  obtain ⟨p,has,_⟩ := parsed.procedure
  obtain ⟨first,proc⟩ := retained wrap origin has
  simp only [renamed,boundHeader,TypeNames.declaration,proc]
  split
  · exact first
  exact ⟨first.file,first.number,first.spelling⟩

private theorem single {i : Nat} (hit : (all text)[i]? = some r) : '\n' ∉ r.slice.toString.toList := by
  have rows := (Text.splitOn_iff text '\n').mp rfl
  exact rows.clean _ (List.mem_of_getElem? (File.field hit))

def SourcePoint (text : String) (file : Option String) (n : Nat) (line : Line) :=
  ∃ r, (all text)[n-1]? = some r ∧ r.number = n ∧ Point (file.getD "<source>") file n r.slice.toString line

theorem Bound.point (b : Bound text file exports types locate p codes) (hit : p.headers[n]? = some h) :
    SourcePoint text file n h.declaration.header := by
  obtain ⟨_,_,r,_,_,_,index,num,_,read,rfl⟩ := b.logical_origin hit
  have point := read.point (single index)
  rw [num] at point
  exact ⟨r,index,num,point⟩

theorem Prepared.point (b : Prepared text file deps exports types p codes) (hit : p.headers[n]? = some h) :
    SourcePoint (input text p) file n h.declaration.header := by
  rcases b with ⟨_,bound⟩|⟨e,raw,_,bound,rfl⟩
  · simp only [input,bound.unexpanded]
    exact bound.point hit
  · exact bound.point hit

theorem header_site (run : Vive.Source.prepareFrame text file deps exports types codes = .ok p)
    (hit : p.headers[n]? = some h) : SourcePoint (input text p) file n h.declaration.header :=
  (prepareFrame_iff.mp run).point hit

end ViveProofs.CoreSyntax.Headers
