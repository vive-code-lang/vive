-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Quotes

/-! Physical names and backtick-delimited symbols under S-FRAME-001. -/
namespace ViveProofs.Grammar.Lexical

private def quotedSymbol : List Char → Bool
  | ['`'] => true
  | '\\' :: c :: rest => c != '\n' && quotedSymbol rest
  | c :: rest => c != '`' && c != '\n' && quotedSymbol rest
  | [] => false

/-- Core names permit hyphens. Backticks delimit one physical symbol
even when it contains punctuation. -/
def physicalName (text : String) : Bool :=
  match text.toList with
  | '`' :: rest => quotedSymbol rest
  | _ => Vive.Identifier.valid text true

private theorem quoted_iff (xs : List Char) : quotedSymbol xs ↔ Lexer.ThroughQuote '`' xs := by
  fun_induction quotedSymbol xs with
  | case1 =>
    exact ⟨fun _ => .close, fun _ => rfl⟩
  | case2 c rest ih =>
    rw [quotedSymbol.eq_2]
    simp only [Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨line,more⟩
      exact .slash (.escaped line more)
    · intro h
      cases h with
      | plain _ _ no _ => contradiction
      | slash body => cases body; exact ⟨by assumption,by assumption⟩
  | case3 c rest notClose notEsc ih =>
    rw [quotedSymbol.eq_3 _ _ notClose notEsc]
    simp only [Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨⟨mark,line⟩,tail⟩
      have ordinary : c ≠ '\\' := by
        intro slash
        cases rest with
        | nil => cases tail
        | cons s rest => exact notEsc s rest slash rfl
      exact .plain line mark ordinary tail
    · intro h
      cases h with
      | close => exact (notClose rfl rfl).elim
      | plain line mark _ more => exact ⟨⟨mark,line⟩,more⟩
      | slash esc => cases esc; exact (notEsc _ _ rfl rfl).elim
  | case4 => exact ⟨fun h => by contradiction, fun h => by cases h⟩

/-- Physical names admit hyphens, or enclose the symbol between
    backticks with the same delimiter rule as the mixed lexer. -/
def PhysicalName (text : String) := Name text true ∨
  ∃ cs, text.toList = '`' :: cs ∧ Lexer.ThroughQuote '`' cs

theorem physical_iff (text : String) : physicalName text ↔ PhysicalName text := by
  unfold physicalName PhysicalName
  split
  · rename_i cs eq
    rw [quoted_iff]
    constructor
    · exact fun h => .inr ⟨_,eq,h⟩
    · rintro (name | ⟨rest,same,h⟩)
      · rw [Name, eq] at name
        have bad : ¬ Initial '`' := by unfold Initial; decide
        exact (bad name.1).elim
      · rw [eq] at same
        cases (List.cons.inj same).2
        exact h
  · rename_i no
    rw [name_iff text true]
    exact ⟨Or.inl,fun h => h.resolve_right (fun ⟨_,eq,_⟩ => no _ eq)⟩

end ViveProofs.Grammar.Lexical
