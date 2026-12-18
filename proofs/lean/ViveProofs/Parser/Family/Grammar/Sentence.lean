-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Static
import ViveProofs.Parser.Family.Block.Read
import ViveProofs.Parser.Family.Grammar.Declared
import ViveProofs.Grammar.Angles.Projection
import ViveProofs.Grammar.Modules

/-! The production scanner places every token of a single-line
    header on its authored line. The bare EBNF derivation thus
    applies directly to the complete static-header read. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form
open Vive.Surface (Token Cursor Site)
open Vive.Surface.Frame (familyHeader)
open Vive.Surface.Frame.DeclarationFamily (readLine)
open Grammar (Derives Sentence Closed)
open Grammar.Lexical (vocabulary)

private theorem site_line {s : Site} {xs : List Char} (clean : '\n' ∉ xs) : (Grammar.Lexer.advance s xs).line = s.line := by
  rw [Grammar.Lexer.advance_line,List.count_eq_zero.mpr clean,Nat.add_zero]

theorem same_line (scan : Scanned path text n ts) (clean : '\n' ∉ text.toList) (member : t ∈ ts.toList) :
    t.line = n := by
  obtain ⟨_,shape,valid⟩ := Grammar.Lexer.lex_located (scanned_iff.mpr scan)
  rw [shape] at member
  rcases List.mem_append.mp member with real|last_
  · obtain ⟨before,after_,partition,eq⟩ := (valid t real).source
    have plain : '\n' ∉ before := by rw [partition,List.mem_append] at clean; exact fun h => clean (.inl h)
    rw [eq]
    exact site_line plain
  · rw [List.mem_singleton.mp last_]; exact site_line clean

private theorem last_clean (scan : Scanned path text n ts) (clean : '\n' ∉ text.toList) (t : Cursor) (input_ : t.tokens = ts) :
    TightEnd t := by
  have line (s : Cursor) (stream : s.tokens = ts) : (token s).line = n := by
    apply same_line scan clean
    rw [←stream]
    exact Terminal.member (stream.symm ▸ scan.terminal)
  exact .inr (by simp [Later,line (prev t) input_,line (advance (prev t)) input_])

theorem static_line (valid : StaticSchema g) (clean : '\n' ∉ text.toList) (scan : Scanned path text n ts)
    (read : Whole (Header none) path ts f) : Derives g vocabulary (ref "static-header") ts.toList.dropLast := by
  obtain ⟨t,head,end_⟩ := read
  exact whole (static valid (input scan) head (last_clean scan clean t head.span.1.tokens)) end_

theorem static_iff : readLine (familyHeader none) path row n = .ok f ↔ Declared.Document (Header none) path row n f :=
  Declared.readLine_iff header_iff

theorem static_sentence (valid : StaticSchema g) (closed_ : Closed g) (clean : '\n' ∉ text.toList)
    (read : readLine (familyHeader none) path text 1 = .ok f) : Sentence g "static-header" path text .mixed := by
  obtain ⟨ts,scan,h⟩ := static_iff.mp read
  exact ⟨ts,scanned_iff.mpr scan,scan.terminal.last,Grammar.Angles.Derives.original closed_
    (Grammar.Layout.Template.carry (static_line valid clean scan h) (by intro; rfl))⟩

theorem static_capture {rows : Array String} (valid : StaticSchema g) (live : start < rows.size) (h : Block path rows start b)
    (line : '\n' ∉ (Block.source rows start b.body.first).toList) :
    ∃ ts, Block.Capture path rows start ts b.body.first ∧ Whole (Header none) path ts b.family ∧
      Derives g vocabulary (ref "static-header") ts.toList.dropLast := by
  obtain ⟨ts,cap,whole_,_⟩ := h
  exact ⟨ts,cap,whole_,static_line valid line (cap.scan live) whole_⟩

end Form

end ViveProofs.Parser.Family
