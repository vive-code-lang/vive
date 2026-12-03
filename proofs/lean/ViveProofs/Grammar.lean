-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Keywords
import ViveProofs.Grammar.Read
import ViveProofs.Grammar.Search
import ViveProofs.Specification

/-!
# Surface S0 syntax

The EBNF and the program are separate inputs. A sentence has a derivation
under the named production for the entire token stream of the source, up
to the lexer’s end marker. The chart search supplies a tree to an independent
checker. The same source text can then enter the usual compiler proof.

The grammar describes token order. The frontend supplies precedence,
name resolution and the interpretation of the resulting syntax. Layout
tokens for indented forms require a separate vocabulary and tokenizer.
-/

namespace ViveProofs.Grammar
open Vive.Surface (Token ParsedModule lex parseModule)

/-- For a successful value lexer the production parser consumes its exact
    token array. This also covers token arrays on which parsing fails. -/
theorem parser_uses_tokens (path : String) :
    ∃ parse : Array Token → Except String ParsedModule, ∀ text ts,
    lex path text 1 = .ok ts → parseModule path text = parse ts := by
  refine ⟨?_, ?_⟩
  rotate_left
  intro text ts h
  unfold parseModule
  change ((match lex path text 1 with | .ok t => pure t | .error e => _) >>= _) = _
  rw [h]
  simp only [pure_bind]
  exact rfl

/-- The production lexer supplies every token up to its final marker. -/
def Sentence (g : Rules) (rule path text : String) : Prop :=
  ∃ ts : Array Token, lex path text 1 = .ok ts ∧ ts.back?.map (·.text) = some "<eof>" ∧
    Derives g Lexical.vocabulary (.ref rule) ts.toList.dropLast

/-- The relation includes exactly the token streams with a finite tree that
    the checker consumes in full. -/
theorem sentence_iff (h : lex path text 1 = .ok ts) (eof : ts.back?.map (·.text) = some "<eof>") :
    Sentence g rule path text ↔
      ∃ tree, check g Lexical.vocabulary (.ref rule) ts.toList.dropLast tree := by
  constructor
  · rintro ⟨_, same, _, d⟩
    cases Except.ok.inj (same.symm.trans h)
    exact derives_iff.mp d
  · intro valid
    exact ⟨ts, h, eof, derives_iff.mpr valid⟩

def recognize (g : Rules) (rule path text : String) : Except String (PLift (Sentence g rule path text)) := do
  match h : lex path text 1 with
  | .error reason => throw reason
  | .ok ts =>
    if eof : ts.back?.map (·.text) = some "<eof>" then
      let v := Lexical.vocabulary
      let some tree := search g v (.ref rule) ts.toList.dropLast
        | throw s!"{path}: no EBNF derivation found for '{rule}'"
      if valid : check g v (.ref rule) ts.toList.dropLast tree then
        return ⟨⟨ts, h, eof, check_sound valid⟩⟩
      throw s!"{path}: invalid EBNF derivation for '{rule}'"
    throw s!"{path}: missing final token"

/-- Syntax and the compiler’s proof refer to the same source string. -/
structure Certificate (ebnf text root : String) where
  rules : Rules
  grammar : read ebnf = .ok rules
  keywords : DeclaredKeywords rules
  sentence : Sentence rules "program" "<source>" text
  program : Specification.Verified
    (fun t : Surface.BraceTranslation text root => Specification.Certificate t.selected)

def certifyBrace (ebnf text root : String) : Except String (Certificate ebnf text root) := do
  match readGrammar : read ebnf with
  | .error reason => throw reason
  | .ok g =>
    if declared : DeclaredKeywords g then
      let parsed ← recognize g "program" "<source>" text
      return ⟨g, readGrammar, declared, parsed.down, ← Specification.certifyBrace text root⟩
    throw "the EBNF 'reserved-word' production differs from the Surface lexical rules"

/-- The same source has a derivation in a closed grammar, is accepted by
    the actual compiler, and has a typed retained body. Use the program’s
    execution certificate for its behavioral properties. -/
theorem Certificate.admitted (c : Certificate ebnf text root) :
    Closed c.rules ∧ Sentence c.rules "program" "<source>" text ∧
    Vive.Compiler.fromSource text = .ok c.program.translation.input ∧
    Vive.Surface.Annotation.WellTyped c.program.translation.body.types
      c.program.translation.body.templates c.program.translation.body.fn :=
  ⟨(read_sound c.grammar).1, c.sentence, c.program.translation.loaded, c.program.translation.entry.1⟩

end ViveProofs.Grammar
