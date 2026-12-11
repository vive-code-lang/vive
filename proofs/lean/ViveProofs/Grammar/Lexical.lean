-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Cursor
import Vive.Core.IR.CCall
import Vive.Source.RecordSyntax
import ViveProofs.Grammar.Derivation
import ViveProofs.Grammar.Identifier
import ViveProofs.Grammar.Integer
import ViveProofs.Grammar.Literals
import ViveProofs.Grammar.ByteLiterals

/-!
# S-LEX-001 token classes

The EBNF applies to complete token spellings. The value parser recognizes
the hard keywords below and also permits a place already named in scope.
Longest-match tokenization, comments and source positions are supplied
by the production lexer. Layout markers require a separate token stream.
-/

namespace ViveProofs.Grammar.Lexical
open Vive.Surface

/-- The hard reserved words of the value grammar. Other quoted words are
    contextual, interpreted by the production that names them. -/
def keywords : List String :=
  ["module", "import", "pub", "domain", "resource", "type", "record", "interface",
   "impl", "const", "view", "edit", "take", "using", "return", "if", "else", "while",
   "for", "parallel", "in", "match", "scope", "break", "continue", "unsafe", "spawn",
   "await", "true", "false"]

theorem reserved_eq (text : String) : Vive.Surface.reserved text = keywords.contains text :=
  Std.HashSet.contains_ofList (l := keywords)

def fragmentWord (s : String) := !["<eof>",";","(",")","[","]","{","}"].contains s

/-- Interpret terminals and lexical classes on the located tokens produced
    by Surface. Each name and literal class has its own spelling rule. -/
def vocabulary : Vocabulary Token where
  literal w t := t.text == w
  token kind t := match kind with
    | "IDENT" => validName t.text
    | "INT" => integer t.text
    | "FLOAT" => floating t.text
    | "STRING" => stringLiteral t.text
    | "BYTE-STRING" => ByteLiterals.byteString t.text
    | "CORE-NAME" => physicalName t.text
    | "C-BASE" => Vive.Core.Foreign.isCBase t.text
    | "GROUP-NAME" => Vive.Source.RecordMembers.bare t.text true
    | "FRAGMENT-TOKEN" => fragmentWord t.text
    | "GROUP-TAIL" => Vive.Source.RecordMembers.bare t.text false
    | _ => false

theorem int_iff (t : Token) : vocabulary.token "INT" t ↔ Lexer.Numeral t.text.toList := by
  change integer t.text ↔ _
  rw [integer_iff, Lexer.numeral_iff]

theorem float_iff (t : Token) : vocabulary.token "FLOAT" t ↔ Floating t.text := floating_iff _

theorem string_iff (t : Token) : vocabulary.token "STRING" t ↔ ∃ value, TextLiteral t.text value :=
  text_literal_iff _

theorem core_name_iff (t : Token) : vocabulary.token "CORE-NAME" t ↔ PhysicalName t.text := physical_iff _

/-- A shorthand group has a distinct first name. Subsequent names
    may use marker spellings up to the permissions delimiter. -/
def groupMarkers := ["read","order","repr","align","allocator","anchored","paired","vtable"]

theorem group_name_iff (t : Token) :
    vocabulary.token "GROUP-NAME" t ↔ Name t.text true ∧ t.text ≠ "derive" ∧ t.text ∉ groupMarkers := by
  simp [vocabulary,Vive.Source.RecordMembers.bare,groupMarkers,name_iff]

theorem group_tail_iff (t : Token) :
    vocabulary.token "GROUP-TAIL" t ↔ Name t.text true ∧ t.text ≠ "derive" := by
  simp [vocabulary,Vive.Source.RecordMembers.bare,name_iff]

/-- Physical operands use the same escape decoder as Core. -/
theorem byte_string_iff (t : Token) :
    vocabulary.token "BYTE-STRING" t ↔ ∃ bytes, ByteLiterals.Token t.text bytes :=
  ByteLiterals.byteString_iff

theorem ident_iff (t : Token) :
    vocabulary.token "IDENT" t ↔ Name t.text ∧ t.text ∉ keywords := by
  simp [vocabulary, validName, name_iff, reserved_eq]

/-- At a real cursor, both the token and the position of the following
    token are determined when a literal succeeds. -/
theorem expect_literal (c : Cursor) (site : c.tokens[c.pos]? = some t) :
    (expect w).finish c = .ok ((), next) ↔
      vocabulary.literal w t ∧ {c with pos := c.pos + 1} = next := by
  obtain ⟨i,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  by_cases h : c.tokens[c.pos].text = w <;>
    simp [Pass.finish, expect, accept, peek, bind, EStateM.bind,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, syntaxError,
      parseError, failAt, vocabulary, i, h]

/-- Identifier recognition includes the contextual places already in scope. -/
theorem identifier_iff (c : Cursor) (site : c.tokens[c.pos]? = some t) :
    identifier.finish c = .ok (u, next) ↔
      (vocabulary.token "IDENT" t ∨ c.hasPlace t.text) ∧ t = u ∧ {c with pos := c.pos + 1} = next := by
  obtain ⟨i,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  change _ ↔ (validName _ ∨ c.hasPlace _) ∧ _
  by_cases h : validName c.tokens[c.pos].text ∨ c.hasPlace c.tokens[c.pos].text <;>
    simp only [Cursor.hasPlace, Bool.or_eq_true] at h <;>
    simp [Pass.finish, identifier, Vive.Surface.take, peek, bind, EStateM.bind,
      pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, syntaxError,
      parseError, failAt, Cursor.hasPlace, vocabulary, i, h]

end ViveProofs.Grammar.Lexical
