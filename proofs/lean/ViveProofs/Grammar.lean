-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Modules
import ViveProofs.Grammar.MixedParser
import ViveProofs.Grammar.Read
import ViveProofs.Specification
import ViveProofs.Grammar.Lexer

/-!
# Surface S0 syntax

The EBNF and the program are separate inputs. A sentence has a derivation
under the named production for the entire token stream of the source. The
same source text can then enter the usual compiler proof. The frontend
supplies precedence, name resolution and interpretation of the syntax.
-/

namespace ViveProofs.Grammar

structure Edition (ebnf : String) where
  rules : Rules
  grammar : read ebnf = .ok rules
  keywords : DeclaredKeywords rules

def readEdition (ebnf : String) : Except String (Edition ebnf) := do
  match h : read ebnf with
  | .error reason => throw reason
  | .ok g =>
    if declared : DeclaredKeywords g then return ⟨g, h, declared⟩
    throw "the EBNF 'reserved-word' production differs from the Surface lexical rules"

/-- Syntax and the compiler’s proof refer to the same source string. -/
structure Certificate (ebnf text root : String) extends Edition ebnf where
  sentence : Sentence rules "program" "<source>" text .value
  program : Specification.Verified
    (fun t : Surface.BraceTranslation text root => Specification.Certificate t.selected)

def certifyBrace (ebnf text root : String) : Except String (Certificate ebnf text root) := do
  let edition ← readEdition ebnf
  let parsed ← recognize edition.rules "program" "<source>" text .value
  return ⟨edition, parsed.down, ← Specification.certifyBrace text root⟩

/-- The same source has a derivation in a closed grammar, is accepted by
    the actual compiler, and has a typed retained body. Use the program’s
    execution certificate for its behavioral properties. -/
theorem Certificate.admitted (c : Certificate ebnf text root) :
    Closed c.rules ∧ Sentence c.rules "program" "<source>" text .value ∧
    Vive.Compiler.fromSource text = .ok c.program.translation.input ∧
    Vive.Surface.Annotation.WellTyped c.program.translation.body.types
      c.program.translation.body.templates c.program.translation.body.fn :=
  ⟨(read_sound c.grammar).1, c.sentence, c.program.translation.loaded, c.program.translation.entry.1⟩

/-- The source at the original declaration's location has a grammar
    derivation. The entry's compilation includes the captured imports. -/
structure FileCertificate (ebnf : String) (files : Vive.Source.Files) (root : String)
    extends Edition ebnf where
  program : Specification.Verified
    (fun t : Surface.Translation files root => Specification.Certificate t.selected)
  entry : Vive.Core.CheckedProc
  found : program.translation.input.findProc? root = some entry
  text : String
  captured : files.sourceTexts.lookup entry.decl.origin = some text
  sentence : Sentence rules "program" entry.decl.origin text

def certifyFile (ebnf : String) (files : Vive.Source.Files) (root : String) :
    Except String (FileCertificate ebnf files root) := do
  let edition ← readEdition ebnf
  let p ← Specification.certify files root
  match found : p.translation.input.findProc? root with
  | none => throw s!"no original declaration for '{root}'"
  | some q =>
    match captured : files.sourceTexts.lookup q.decl.origin with
    | none => throw s!"missing source at '{q.decl.origin}'"
    | some text =>
      let parsed ← recognize edition.rules "program" q.decl.origin text
      return ⟨edition, p, q, found, text, captured, parsed.down⟩

open Vive.Compiler.Correspondence in
/-- The selected implementation at the root originates in the declaration
    whose file supplied the grammar witness. -/
theorem FileCertificate.origin (c : FileCertificate ebnf files root) :
    let t := c.program.translation.selected
    ∃ m ∈ t.whole.members, t.whole.meaning.findProc? root = some m.proc ∧
      t.graph.findProc? root = some m.actual ∧
      Selection.Original t.selection.context ⟨root, []⟩ (Vive.Compiler.Package.Body.pack c.entry) m.chosen := by
  let t := c.program.translation
  obtain ⟨_, q, _, found, _⟩ := t.selected.entry
  obtain ⟨original, m, input, member, source, same, origin⟩ := t.definition found t.selected.selection.instance_
  cases Option.some.inj (input.symm.trans c.found)
  exact ⟨m, member, source, same.symm ▸ found, origin⟩

end ViveProofs.Grammar
