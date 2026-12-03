-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Module
import ViveProofs.Parser.StatementSyntax
import ViveProofs.Grammar.Lexer.ParserInput
import ViveProofs.Grammar.Lexer.Programs
import ViveProofs.Grammar.Angles.Projection

/-! Public parser results on original source text. The lexical premise
is a longest-match judgment on Unicode scalars. A module with immediately parsed bodies
has a grammar derivation after removal of its unique final marker.
The statement rules are supplied by the same grammar edition. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token parseModule lex lexMixed)
open Grammar (Rules Profile Closed Supplies)
open Grammar.Lexer (ParserInput)
open Grammar.Rule (ref)

theorem source_iff : parseModule path text role = .ok m ↔
    ∃ tokens t, ParserInput path text false tokens ∧ ModuleForm parserBodies path role (start path tokens) m t := by
  simp only [parseModule_iff,Grammar.Lexer.valueTokens_iff]

/-- Static obligations for interpreting the value reader in an edition
of the EBNF. They can be checked once for the whole grammar. -/
structure ProgramRules (g : Rules) : Prop where
  closed : Closed g
  shapes : Supplies g programShapes
  statements : Supplies g statementShapes
  sentinel : excludesSentinel g

def checkProgramRules (g : Rules) : Except String (PLift (ProgramRules g)) := do
  let shapes ← Grammar.supply g programShapes
  let statements ← Grammar.supply g statementShapes
  if closed : Closed g then
    if safe : excludesSentinel g then return ⟨closed,shapes.down,statements.down,safe⟩
    throw "the grammar admits the end marker as a literal"
  throw "the module grammar is not closed"

theorem source_blocks (ok : ProgramRules g) (input : ParserInput path text places ts) : Blocks g (start path ts) := by
  have ctx : Parser.Ordinary (start path ts) := ⟨rfl, lexMixed_ranked (Grammar.Lexer.lexMixed_ok_iff.mpr input.1)⟩
  intro s stmts t span read
  exact ⟨readBlock_framed read, block_syntax read ok.statements (ctx.next span) (start_plain.span span)⟩

private theorem terminated (h : ParserInput path text places ts) : Terminated ts := by
  have mixed := Grammar.Lexer.lexMixed_ok_iff.mpr h.1
  exact ⟨Grammar.Lexer.lexMixed_back mixed,fun at_ => Grammar.Lexer.lexMixed_eof_iff mixed at_⟩

/-- The strict value lexer is preferred. A successful lexical fallback
has a declaration head accepted by the physical procedure reader. -/
def readerProfile (path text : String) : Profile :=
  if (lex path text 1).isOk then .value else .mixed

theorem parseModule_derives (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    ∃ ts t, ParserInput path text false ts ∧ ModuleForm parserBodies path .source (start path ts) m t ∧
      t.pos + 1 = ts.size ∧ Grammar.Derives g Grammar.Lexical.vocabulary (ref "program") ts.toList.dropLast := by
  obtain ⟨ts,t,input,form⟩ := source_iff.mp read
  exact ⟨ts,t,input,form,form.derives ordinary ok.shapes ok.sentinel (source_blocks ok input) (terminated input)⟩

theorem parseModule_sentence (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    Grammar.Sentence g "program" path text (readerProfile path text) := by
  obtain ⟨ts,_,input,_,_,derives⟩ := parseModule_derives read ordinary ok
  have mixed := Grammar.Lexer.lexMixed_ok_iff.mpr input.1
  have back := (terminated input).back
  cases strict : lex path text 1 with
  | error _ =>
    simp only [readerProfile,strict,Except.isOk,Bool.false_eq_true,↓reduceIte]
    exact ⟨ts,mixed,back,Grammar.Angles.Derives.original ok.closed derives⟩
  | ok tokens =>
    cases Except.ok.inj ((Grammar.Lexer.lexMixed_of_lex strict).symm.trans mixed)
    simp only [readerProfile,strict,Except.isOk,↓reduceIte]
    exact ⟨ts,strict,back,derives⟩

theorem parseModule_syntax (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    Grammar.Lexer.Syntax g "program" path text (readerProfile path text) :=
  Grammar.Lexer.sentence_iff.mp (parseModule_sentence read ordinary ok)

theorem parseModule_recognized (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    (Grammar.recognize g "program" path text (readerProfile path text)).isOk :=
  (Grammar.recognize_iff ok.closed _).mpr (parseModule_sentence read ordinary ok)

end ViveProofs.Parser.Declarations
