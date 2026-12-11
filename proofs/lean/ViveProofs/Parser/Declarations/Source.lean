-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Module
import ViveProofs.Parser.Declarations.Boundaries
import ViveProofs.Parser.Operations.Shapes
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
open Grammar (Rules Closed Supplies)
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
  operations : Supplies g Operations.operationShapes
  sentinel : excludesSentinel g
  boundaries : BoundaryRules g

def checkProgramRules (g : Rules) : Except String (PLift (ProgramRules g)) := do
  let shapes ← Grammar.supply g programShapes
  let statements ← Grammar.supply g statementShapes
  let operations ← Grammar.supply g Operations.operationShapes
  let bounds ← boundaryRules g
  if closed : Closed g then
    if safe : excludesSentinel g then return ⟨closed,shapes.down,statements.down,operations.down,safe,bounds.down⟩
    throw "the grammar admits the end marker as a literal"
  throw "the module grammar is not closed"

theorem source_ordinary (input : ParserInput path text places ts) : Parser.Ordinary (start path ts) := by
  rcases input with strict | ⟨_,mixed,_⟩
  · exact Parser.Ordinary.ofLex (Grammar.Lexer.lex_ok_iff.mpr strict) rfl
  · exact Parser.Ordinary.ofMixed (Grammar.Lexer.lexMixed_ok_iff.mpr mixed) rfl

theorem source_blocks (ok : ProgramRules g) (input : ParserInput path text places ts) : Blocks g (start path ts) := by
  have ctx := source_ordinary input
  constructor
  · intro s stmts t span read
    exact block_syntax read ok.statements (ctx.next span) (start_plain.span span)
  · intro s stmts t span read
    have plain := start_plain.span span
    cases (definitionBody_iff (ctx.next span)).mp read with
    | braced _ body => exact .inl (StatementShapes.block_tree ok.statements plain body).2
    | concise arrow result =>
      have c := StatementShapes.Children.of_commands (child := Statement) ok.statements (StatementShapes.statement_form ok.statements)
      exact .inr (StatementShapes.saved (StatementShapes.concise_syntax c ok.statements plain arrow result) _ _)

theorem terminated (h : ParserInput path text places ts) : Terminated ts := by
  rcases h with strict | ⟨_,mixed,_⟩
  · have lexed := Grammar.Lexer.lex_ok_iff.mpr strict
    exact ⟨Grammar.Lexer.lex_back lexed,fun at_ => Grammar.Lexer.lex_eof_iff lexed at_⟩
  · have lexed := Grammar.Lexer.lexMixed_ok_iff.mpr mixed
    exact ⟨Grammar.Lexer.lexMixed_back lexed,fun at_ => Grammar.Lexer.lexMixed_eof_iff lexed at_⟩

/-- The strict value lexer is preferred. A successful lexical fallback
has a declaration head accepted by the physical procedure reader. -/
def readerProfile (path text : String) : Grammar.Profile :=
  if (lex path text 1).isOk then .value else .mixed

theorem parseModule_derives (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    ∃ ts t, ParserInput path text false ts ∧ ModuleForm parserBodies path .source (start path ts) m t ∧
      t.pos + 1 = ts.size ∧ Grammar.Derives g Grammar.Lexical.vocabulary (ref "program") ts.toList.dropLast := by
  obtain ⟨ts,t,input,form⟩ := source_iff.mp read
  exact ⟨ts,t,input,form,form.derives ordinary ok.shapes ok.sentinel (source_blocks ok input) (terminated input)⟩

theorem reader_sentence (input : ParserInput path text false ts) (closed : Closed g)
    (derives : Grammar.Derives g Grammar.Lexical.vocabulary (ref "program") ts.toList.dropLast) :
    Grammar.Sentence g "program" path text (readerProfile path text) := by
  have back := (terminated input).back
  rcases input with strict | ⟨⟨err,reject⟩,mixed,_⟩
  · have lexed := Grammar.Lexer.lex_ok_iff.mpr strict
    simp only [readerProfile,lexed,Except.isOk,↓reduceIte]
    exact ⟨ts,lexed,back,derives⟩
  · have failed := Grammar.Lexer.lex_error_iff.mpr reject
    simp only [readerProfile,failed,Except.isOk,Bool.false_eq_true,↓reduceIte]
    exact ⟨ts,Grammar.Lexer.lexMixed_ok_iff.mpr mixed,back,Grammar.Angles.Derives.original closed derives⟩

theorem parseModule_sentence (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    Grammar.Sentence g "program" path text (readerProfile path text) := by
  obtain ⟨ts,_,input,_,_,derives⟩ := parseModule_derives read ordinary ok
  exact reader_sentence input ok.closed derives

theorem parseModule_syntax (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    Grammar.Lexer.Syntax g "program" path text (readerProfile path text) :=
  Grammar.Lexer.sentence_iff.mp (parseModule_sentence read ordinary ok)

theorem parseModule_recognized (read : parseModule path text = .ok m)
    (ordinary : Plain m.declarations.toList) (ok : ProgramRules g) :
    (Grammar.recognize g "program" path text (readerProfile path text)).isOk :=
  (Grammar.recognize_iff ok.closed _).mpr (parseModule_sentence read ordinary ok)

end ViveProofs.Parser.Declarations
