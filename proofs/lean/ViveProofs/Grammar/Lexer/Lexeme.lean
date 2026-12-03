-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Names
import ViveProofs.Grammar.Lexer.Decoding
import ViveProofs.Grammar.Lexer.Quotes
import ViveProofs.Grammar.Lexer.Punctuation

/-! The lexical alternatives before keywords, escape decoding and parsing.
    Initial scalars distinguish the classes, so a maximal spelling in
    the selected class is maximal over the complete token vocabulary. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

inductive Lexeme (mixed : Bool) : Spelling
  | name (h : Name xs) : Lexeme mixed xs
  | integer (h : Numeral xs) : Lexeme mixed xs
  | punctuation (h : Punctuation mixed xs) : Lexeme mixed xs
  | quoted (enabled : mixed = true) (q : Quote c) (body : ThroughQuote c cs) : Lexeme mixed (c :: cs)

theorem Numeral.first (h : Numeral (c :: cs)) : Digit false c := by
  cases h with
  | decimal d => exact d.1
  | hex _ => decide

local instance (c : Char) : Decidable (Lexical.Initial c) := by unfold Lexical.Initial; infer_instance

private theorem marks_other (h : Punctuation mode (c :: cs)) :
    ¬Lexical.Initial c ∧ ¬Digit false c ∧ ¬Quote c := by
  have base : ∀ c ∈ singles, ¬Lexical.Initial c ∧ ¬Digit false c ∧ ¬Quote c := by decide +kernel
  rcases h.begins with g | ⟨_, (rfl | rfl)⟩
  · exact base _ g
  · decide
  · decide

private theorem quote_other (q : Quote c) : ¬Lexical.Initial c ∧ ¬Digit false c := by
  rcases q with rfl | rfl <;> decide

private theorem name_not_digit (h : Lexical.Initial c) : ¬Digit false c := by
  intro digit
  have h := (lead_letter _).mpr h
  exact digit_not_letter digit h

theorem Lexeme.as_numeral (h : Lexeme mode (c :: cs)) (digit : Digit false c) : Numeral (c :: cs) := by
  cases h with
  | name n => exact (name_not_digit n.1 digit).elim
  | integer n => exact n
  | punctuation n => exact ((marks_other n).2.1 digit).elim
  | quoted _ q _ => exact ((quote_other q).2 digit).elim

theorem Lexeme.as_name (h : Lexeme mode (c :: cs)) (name : Lexical.Initial c) : Name (c :: cs) := by
  cases h with
  | name n => exact n
  | integer n => exact (name_not_digit name n.first).elim
  | punctuation n => exact ((marks_other n).1 name).elim
  | quoted _ q _ => exact ((quote_other q).1 name).elim

theorem Lexeme.mode_of_quote (h : Lexeme mode (c :: cs)) (quote : Quote c) : mode = true := by
  cases h with
  | name n => exact ((quote_other quote).1 n.1).elim
  | integer n => exact ((quote_other quote).2 n.first).elim
  | punctuation n => exact ((marks_other n).2.2 quote).elim
  | quoted m _ _ => exact m

theorem Lexeme.not_nil : ¬Lexeme mode [] := by
  intro h
  cases h with
  | name n => contradiction
  | integer n => cases n; contradiction
  | punctuation p => cases p

theorem Lexeme.line (h : Lexeme mode w) : SingleLine w := by
  cases h with
  | name n => exact fun _ m => (n.plain _ m).2
  | integer n => exact fun _ m => (n.plain _ m).2
  | punctuation n => exact fun _ m => (n.plain _ m).2
  | quoted _ q rest => exact List.forall_mem_cons.mpr ⟨q.not_lf, rest.line q⟩

theorem Lexeme.plain (h : Lexeme mode w) (split : c :: cs = w ++ tail)
    (ordinary : ¬(mode = true ∧ Quote c)) : Run Plain w := by
  cases h with
  | name n => exact n.plain
  | integer n => exact n.plain
  | punctuation n => exact n.plain
  | quoted m q _ =>
    cases (List.cons.inj split).1
    exact (ordinary ⟨m, q⟩).elim

theorem Lexeme.quote_tail (mode : mixed = true) (quote : Quote c) :
    Lexeme mixed (c :: cs) ↔ ThroughQuote c cs := by
  constructor
  · intro h
    cases h with
    | name n => exact ((quote_other quote).1 n.1).elim
    | integer n => exact ((quote_other quote).2 n.first).elim
    | punctuation n => exact ((marks_other n).2.2 quote).elim
    | quoted _ _ tail => exact tail
  · exact .quoted mode quote

/-- The spelling up to the closing quote is maximal even when the
    following source begins immediately with another token. -/
theorem Lexeme.quoted_longest (quote : Quote c) (body : ThroughQuote c cs) (rest : List Char) :
    Longest (Lexeme true) ((c :: cs) ++ rest) (c :: cs) rest := by
  apply (body.longest quote rest).prepend (.quoted rfl quote body)
  exact fun _ _ _ h => (Lexeme.quote_tail rfl quote).mp h

/-- In a prefix that begins with the chosen character, every competing
    token spelling has that same first character. -/
private theorem compete {f : Spelling} (head : ∀ cs, Lexeme mode (c :: cs) → f (c :: cs))
    (eq : c :: xs = w ++ tail) (valid : Lexeme mode w) : f w := by
  cases w with
  | nil => exact (Lexeme.not_nil valid).elim
  | cons x rest =>
    cases (List.cons.inj eq).1
    exact head _ valid

private theorem Tested.promote (tested : Tested f (c :: cs) result)
    (wrap : ∀ {w}, f w → Lexeme mode w) (head : ∀ ds, Lexeme mode (c :: ds) → f (c :: ds)) :
    Tested (Lexeme mode) (c :: cs) result := by
  rcases tested with ⟨w, rest, best, span⟩ | ⟨empty, miss⟩
  · exact .inl ⟨w, rest, ⟨best.split, wrap best.valid,
      fun _ _ eq h => best.longest _ _ eq (compete head eq h)⟩, span⟩
  · exact .inr ⟨empty, fun _ _ eq h => miss _ _ eq (compete head eq h)⟩

/-- Characterize a complete word read outside quotes and comments.
    The result uses the longest viable lexical spelling across all classes.
    The empty sentinel indicates that no candidate exists. -/
theorem word_longest (h : Suffix s pos (c :: cs)) (ordinary : ¬(mode = true ∧ Quote c)) :
    Tested (Lexeme mode) (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  by_cases name : Lexical.Initial c
  · apply Tested.promote (.inl (name_longest h name)) Lexeme.name
    exact fun _ t => t.as_name name
  by_cases digit : Digit false c
  · apply Tested.promote (.inl (integer_longest h digit)) Lexeme.integer
    exact fun _ t => t.as_numeral digit
  apply Tested.promote (punctuation_longest h name digit) Lexeme.punctuation
  intro tail t
  cases t with
  | name n => exact (name n.1).elim
  | integer n => exact (digit n.first).elim
  | punctuation n => exact n
  | quoted m q _ => exact (ordinary ⟨m,q⟩).elim

end ViveProofs.Grammar.Lexer
