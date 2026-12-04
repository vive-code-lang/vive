-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Pieces
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Anchor
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Spelling

/-! A successful production parse of a braced declaration identifies the editor’s exact sequence of authored name tokens and its displayed range. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Cursor lexFrame)
open Parser (token Reads)
open Parser.Operands (input render)
open Parser.Frames (Live)
open Vive.Surface.Frame (parseDeclaration)

theorem active {s : Cursor} (lex : lexFrame path text 1 = .ok s.tokens) (cmd : (token s).text = "proc") : Live s :=
  (show Parser.Declarations.Terminated s.tokens from
    ⟨Grammar.Lexer.lexMixed_back lex,Grammar.Lexer.lexMixed_eof_iff lex⟩).at (by simp [cmd])

structure Declared (path text ident : String) (line col : Nat) where
  site : Token × Token
  raw : After (Document.parse path text) ident line col site
  printed : Printed path text line col ident site

theorem Declared.lookup (value : Declared path text ident line col) :
    (Document.parse path text).findProcedure ident line col = some value.site := selected value.raw

theorem Opening.declared (h : Opening s ident line col) (lex : lexFrame path text 1 = .ok s.tokens) :
    Nonempty (Declared path text ident line col) := by
  obtain ⟨cmd,rfl,rfl,parts,tail_,stream,nonempty,clean,rfl⟩ := h
  have eq := opened (active lex cmd)
  rw [stream] at eq
  have parts_ : real parts = parts := List.filter_eq_self.mpr (by intro t mem;simpa using clean t mem)
  have full : real s.tokens.toList = real (s.tokens.toList.take s.pos) ++ token s :: (parts ++ real tail_) := by
    refine (congrArg real eq).trans ?_
    unfold real at *
    simp [cmd,parts_]
  obtain ⟨site,range⟩ := possible parts (later := real tail_) nonempty
  have seen := lexed lex full cmd range
  have pos := (row_range lex (t := token s) (by rw [full];simp)).1
  obtain ⟨printed⟩ := seen.printed pos
  exact ⟨⟨site,seen,printed⟩⟩

theorem parsed_header (form : Parser.Frames.Procedure file s decl t)
    (lex : lexFrame path text 1 = .ok s.tokens) :
    Nonempty (Declared path text decl.procedure.name decl.header.number decl.header.column) := by
  have cmd : (token s).text = "proc" := by cases form; assumption
  exact (opening form (active lex cmd)).declared lex

/-- No condition on whitespace, comments, quoting, position, or
    number of parts. Real lexing and a successful braced declaration
    read supply the editor's actual keyword and displayed name. -/
theorem procedure (lex : lexFrame path text 1 = .ok s.tokens)
    (read_ : Reads (parseDeclaration file path_) s decl t) :
    Nonempty (Declared path text decl.procedure.name decl.header.number decl.header.column) := by
  have cmd : (token s).text = "proc" := by
    unfold parseDeclaration at read_
    obtain ⟨_,_,begin_,next⟩ := (Parser.reads_bind ..).mp read_
    cases (Parser.reads_peek.mp begin_).2
    obtain ⟨_,_,kw,_⟩ := (Parser.reads_bind ..).mp next
    exact (Parser.reads_expect.mp kw).1
  exact parsed_header ((Parser.Frames.procedure_iff (active lex cmd)).mp read_) lex

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
