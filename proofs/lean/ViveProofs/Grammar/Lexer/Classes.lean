-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexical
import ViveProofs.Grammar.Lexer.Locations

/-! Classification of complete lexical tokens. Compound words can
    assemble several such tokens, as for a name
    containing a hyphen. Quoted forms require the mixed lexer. -/
namespace ViveProofs.Grammar.Lexer

theorem Lexeme.float_mode {text : String} (h : Lexeme mode text.toList) (fl : Lexical.Floating text) : mode = true := by
  obtain ⟨_,_,eq,d⟩ := fl.initial
  rw [eq] at h
  cases h.as_number d with
  | integer n => exact (fl.not_numeral (eq.symm ▸ n)).elim
  | float enabled _ => exact enabled

theorem Lexeme.quoted_mode {text : String} (h : Lexeme mode text.toList)
    (q : Lexical.stringLiteral text ∨ ByteLiterals.byteString text) : mode = true := by
  have open_ : ∃ cs, text.toList = '"' :: cs := by
    rcases q with q | q
    · obtain ⟨_,_,eq,_⟩ := (Lexical.text_literal_iff _).mp q
      exact ⟨_,eq⟩
    · obtain ⟨_,_,_,eq,_⟩ := ByteLiterals.byteString_iff.mp q
      exact ⟨_,eq⟩
  obtain ⟨_,eq⟩ := open_
  rw [eq] at h
  exact h.mode_of_quote (by decide)

theorem name_hyphen (h : Lexical.Name text) : Lexical.Name text true := by
  rcases text with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  · refine ⟨h.1,fun x m => ?_⟩
    rcases h.2 x m with name | digit | ⟨no,_⟩
    · exact .inl name
    · exact .inr (.inl digit)
    · contradiction

/-- The physical names read in a single token. -/
def SingleName (mixed : Bool) (text : String) :=
  Lexical.Name text ∨ (mixed = true ∧ ∃ cs, text.toList = '`' :: cs ∧ ThroughQuote '`' cs)

theorem Lexeme.physical {text : String} (h : Lexeme mode text.toList) :
    Lexical.PhysicalName text ↔ SingleName mode text := by
  constructor
  · rintro (name | ⟨cs,eq,body⟩)
    · apply Or.inl
      unfold Lexical.Name at name ⊢
      cases eq : text.toList with
      | nil => rw [eq] at name; contradiction
      | cons c cs =>
        rw [eq] at name h
        exact h.as_name name.1
    · rw [eq] at h
      exact .inr ⟨h.mode_of_quote (by decide),cs,eq,body⟩
  · exact fun x => x.imp name_hyphen And.right

/-- Complete tokens emitted by either scanner obey these profile
    restrictions before physical operand assembly. -/
theorem LocatedStream.classes (s : LocatedStream mode site src ts) (m : t ∈ ts.dropLast) :
    (Lexical.vocabulary.token "FLOAT" t → mode = true) ∧
    ((Lexical.vocabulary.token "STRING" t ∨ Lexical.vocabulary.token "BYTE-STRING" t) → mode = true) ∧
    (Lexical.vocabulary.token "CORE-NAME" t ↔ SingleName mode t.text) := by
  have h := (s.tokens.2 _ m).2.form
  rw [Lexical.float_iff,Lexical.core_name_iff]
  exact ⟨h.float_mode,h.quoted_mode,h.physical⟩

theorem Lexeme.unquoted {text : String} (h : Lexeme mode text.toList) :
    Lexical.Name text true ↔ Lexical.Name text := by
  refine ⟨?_,name_hyphen⟩
  intro name_
  rcases text with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  · exact h.as_name name_.1

theorem LocatedStream.group_name (s : LocatedStream mode site src ts) (m : t ∈ ts.dropLast) :
    Lexical.vocabulary.token "GROUP-NAME" t ↔ Lexical.Name t.text ∧ t.text ≠ "derive" ∧ t.text ∉ Lexical.groupMarkers := by
  rw [Lexical.group_name_iff,((s.tokens.2 _ m).2.form).unquoted]

theorem LocatedStream.group_tail (s : LocatedStream mode site src ts) (m : t ∈ ts.dropLast) :
    Lexical.vocabulary.token "GROUP-TAIL" t ↔ Lexical.Name t.text ∧ t.text ≠ "derive" := by
  rw [Lexical.group_tail_iff,((s.tokens.2 _ m).2.form).unquoted]

end ViveProofs.Grammar.Lexer
