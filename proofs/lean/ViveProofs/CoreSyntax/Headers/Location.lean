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
open Parser.Headers (Tokens Point Initial)

theorem Read.point (h : Read ctx s r ov raw) (one : '\n' ∉ r.slice.toString.toList) :
    Point ctx.path ctx.file r.number r.slice.toString (renamed ctx s raw).declaration.header := by
  obtain ⟨ts,read,header⟩ := bind_ok h.1
  obtain ⟨tokens,lex,next_⟩ := bind_ok read
  cases next_
  have parsed := Parser.Headers.parseTokens_iff.mp header
  have scan := Grammar.Lexer.lexMixed_ok_iff.mp lex
  have same : ∀ x, Initial tokens x → Initial (if ctx.types.isEmpty then tokens else dimensionTokens ctx.types tokens) x := by
    intro x before
    split
    · exact before
    · exact Dimensions.initial before
  have first := parsed.point scan one same
  obtain ⟨p,proc,_⟩ := parsed.procedure
  simp only [renamed,TypeNames.declaration,proc]
  split
  · exact first
  exact ⟨first.file,first.number,first.spelling⟩

private theorem single {i : Nat} (hit : (all text)[i]? = some r) : '\n' ∉ r.slice.toString.toList := by
  have rows := (Text.splitOn_iff text '\n').mp rfl
  exact rows.clean _ (List.mem_of_getElem? (File.field hit))

def SourcePoint (text : String) (file : Option String) (n : Nat) (line : Line) :=
  ∃ r, (all text)[n-1]? = some r ∧ r.number = n ∧ Point (file.getD "<source>") file n r.slice.toString line

theorem Bound.point (b : Bound text file exports types locate p) (hit : p.headers[n]? = some h) :
    SourcePoint text file n h.declaration.header := by
  obtain ⟨_,_,r,_,_,_,index,num,_,read,rfl⟩ := b.logical_origin hit
  have point := read.point (single index)
  rw [num] at point
  exact ⟨r,index,num,point⟩

theorem Prepared.point (b : Prepared text file deps exports types p codes) (hit : p.headers[n]? = some h) :
    SourcePoint (input text p) file n h.declaration.header := by
  rcases b with ⟨_,bound⟩|⟨e,raw,_,bound,rfl⟩
  · have plain : p.expansion = none := by obtain ⟨_,_,rfl⟩ := bound; rfl
    simp only [input,plain]
    exact bound.point hit
  · exact bound.point hit

theorem header_site (run : Vive.Source.prepareFrame text file deps exports types codes = .ok p)
    (hit : p.headers[n]? = some h) : SourcePoint (input text p) file n h.declaration.header :=
  (prepareFrame_iff.mp run).point hit

end ViveProofs.CoreSyntax.Headers
