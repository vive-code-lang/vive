-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tokens.Declaration
import ViveProofs.Inference.Origins.Original

/-! Both endpoints of the checked lexical edge are maximal identifiers in the actual source text. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Grammar.Lexer (Located LocatedStream ParserInput)
open ViveProofs.Parser.Modules (Document)

theorem Present.located (h : Present ts t) (stream : LocatedStream mode site src ts.toList) :
    Located mode site src t := by
  obtain ⟨body,eq,all⟩ := stream
  obtain ⟨mem,name⟩ := h
  rw [eq] at mem
  rcases List.mem_append.mp mem with hit|last
  · exact all _ hit
  · cases List.mem_singleton.mp last
    have no : validName "<eof>" = false := by decide
    change validName "<eof>" = true at name
    rw [no] at name
    cases name

abbrev Lexed (mode : Bool) (text : String) (t : Token) := Located mode (.atPosition 1 1) text.toList t

def Exact (text : String) (k : Key) (binder : Token) :=
  ∃ mode use, Lexed mode text use ∧ Lexed mode text binder ∧ use.toSite.key = k ∧ use.text = binder.text ∧ validName binder.text

theorem Pair.exact_ (pair : Pair ts k binder) (src : ParserInput path_ text places ts) : Exact text k binder := by
  obtain ⟨end_,use,seen,where_,same⟩ := pair
  rcases src with read|⟨_,read,_⟩
  · exact ⟨false,use,seen.located read.locations,end_.located read.locations,where_,same,end_.2⟩
  · exact ⟨true,use,seen.located read.locations,end_.located read.locations,where_,same,end_.2⟩

/-- The source contains a pair of maximal lexer tokens with identical
    identifier spelling, at the original use and binder positions. -/
theorem exact_tokens (h : Document label text file m frame) (mem : d ∈ m.declarations) (edge : Edge d k t) :
    Exact text k t := by
  obtain ⟨_,src,pair⟩ := document_pair h mem edge
  exact pair.exact_ src

theorem graph (docs : Effects.Link.Documents g) (edge : SourceAt g source_ site k t) :
    ∃ u ∈ g.modules, u.label = source_ ∧ Exact u.source k t := by
  obtain ⟨u,member,eq,_,seen,_,p⟩ := edge
  obtain ⟨_,form⟩ := docs.syntax_ u member
  exact ⟨u,member,eq,exact_tokens form seen p⟩

end ViveProofs.Inference.Origins.Tokens
