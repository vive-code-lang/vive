-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups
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
    backticks with the same delimiter rule as the lexer. -/
def PhysicalName (text : String) := Name text true ∨
  ∃ cs, text.toList = '`' :: cs ∧ Lexer.ThroughQuote '`' cs

private theorem delimited (xs : List Char) (ok : ∀ c ∈ xs, c ≠ '\n' ∧ c ≠ '`' ∧ c ≠ '\\') :
    Lexer.ThroughQuote '`' (xs ++ ['`']) := by
  induction xs with
  | nil => exact .close
  | cons c cs ih =>
    obtain ⟨a,b,d⟩ := ok c (.head cs)
    exact .plain a b d (ih (fun x member => ok x (.tail c member)))

theorem member_spelling (w : String) :
    w = Vive.Source.memberName w ∨ w.toList = '`' :: ((Vive.Source.memberName w).toList ++ ['`']) := by
  unfold Vive.Source.memberName
  split
  · rename_i yes
    obtain ⟨start,stop⟩ := Bool.and_eq_true_iff.mp yes
    let tail := w.drop 1
    have head : w.toList = '`' :: tail.toList := by
      obtain ⟨xs,eq⟩ := List.head?_eq_some_iff.mp ((Text.front_iff w _ (by decide)).mp start)
      change w.data = '`' :: (w.drop 1).data
      change w.data = '`' :: xs at eq
      rw [Text.drop_eq,eq]; rfl
    exact .inr (head.trans (congrArg (List.cons '`') ((Text.endsWith_dropRight tail "`").mp stop)))
  · exact .inl rfl

theorem member_colon (w : String) : ':' ∈ w.toList ↔ ':' ∈ (Vive.Source.memberName w).toList := by
  rcases member_spelling w with plain | quoted
  · rw [← plain]
  · rw [quoted]; simp

theorem member_no_colon (n : Name (Vive.Source.memberName w) true) : ':' ∉ w.toList :=
  mt (member_colon w).mp (n.excludes (by unfold Subsequent Initial; decide))

theorem physical_member (n : Name (Vive.Source.memberName w) true) : PhysicalName w := by
  rcases member_spelling w with plain | quoted
  · exact .inl (plain.symm ▸ n)
  · refine .inr ⟨_,quoted,?_⟩
    apply delimited
    intro c member
    have banned (a : Char) (bad : ¬ Subsequent a true) : c ≠ a :=
      fun eq => n.excludes bad (eq ▸ member)
    refine ⟨banned _ ?_,banned _ ?_,banned _ ?_⟩ <;> unfold Subsequent Initial <;> decide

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
