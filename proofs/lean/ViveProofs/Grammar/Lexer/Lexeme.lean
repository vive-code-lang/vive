-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Names
import ViveProofs.Grammar.Lexer.Decoding
import ViveProofs.Grammar.Lexer.Numbers
import ViveProofs.Grammar.Lexer.Quotes
import ViveProofs.Grammar.Lexer.Punctuation

/-! The lexical alternatives before keywords, escape decoding and parsing.
    The prefix b" selects a byte operand. In other cases the first
    scalar distinguishes the class. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

inductive Lexeme (mixed : Bool) : Spelling
  | name (h : Name xs) : Lexeme mixed xs
  | number (h : Numeric xs) : Lexeme mixed xs
  | punctuation (h : Punctuation mixed xs) : Lexeme mixed xs
  | binary (body : ThroughQuote '"' cs) : Lexeme mixed ('b' :: '"' :: cs)
  | quoted (enabled : mixed = true) (q : Quote c) (body : ThroughQuote c cs) : Lexeme mixed (c :: cs)

local instance (c : Char) : Decidable (Lexical.Initial c) := by unfold Lexical.Initial; infer_instance

private theorem marks_other (h : Punctuation mode (c :: cs)) :
    ¬Lexical.Initial c ∧ ¬Digit false c ∧ ¬Quote c := by
  have base : ∀ c ∈ singles, ¬Lexical.Initial c ∧ ¬Digit false c ∧ ¬Quote c := by decide +kernel
  rcases h.begins with g | ⟨_, rfl⟩
  · exact base _ g
  · decide

private theorem quote_other (q : Quote c) : ¬Lexical.Initial c ∧ ¬Digit false c := by
  rcases q with rfl | rfl <;> decide

private theorem name_not_digit (h : Lexical.Initial c) : ¬Digit false c := by
  intro digit
  have h := (lead_letter _).mpr h
  exact digit_not_letter digit h

theorem Lexeme.as_number (h : Lexeme mode (c :: cs)) (digit : Digit false c) : Numeric (c :: cs) := by
  cases h with
  | binary _ => contradiction
  | name n => exact (name_not_digit n.1 digit).elim
  | number n => exact n
  | punctuation n => exact ((marks_other n).2.1 digit).elim
  | quoted _ q _ => exact ((quote_other q).2 digit).elim

theorem Lexeme.as_name (h : Lexeme mode (c :: cs)) (name : Lexical.Initial c)
    (ordinary : ¬(c = 'b' ∧ cs.head? = some '"')) : Name (c :: cs) := by
  cases h with
  | binary _ => exact (ordinary ⟨rfl,rfl⟩).elim
  | name n => exact n
  | number n => exact (name_not_digit name n.first).elim
  | punctuation n => exact ((marks_other n).1 name).elim
  | quoted _ q _ => exact ((quote_other q).1 name).elim

theorem Lexeme.mode_of_quote (h : Lexeme mode (c :: cs)) (quote : Quote c) : mode = true := by
  cases h with
  | name n => exact ((quote_other quote).1 n.1).elim
  | binary _ => contradiction
  | number n => exact ((quote_other quote).2 n.first).elim
  | punctuation n => exact ((marks_other n).2.2 quote).elim
  | quoted m _ _ => exact m

theorem Lexeme.not_nil : ¬Lexeme mode [] := by
  intro h
  cases h with
  | name n => contradiction
  | number n => exact Numeric.not_nil n
  | punctuation p => cases p

theorem Lexeme.line (h : Lexeme mode w) : SingleLine w := by
  cases h with
  | name n => exact fun _ m => (n.plain _ m).2
  | number n => exact fun _ m => (n.plain _ m).2
  | punctuation n => exact fun _ m => (n.plain _ m).2
  | binary rest =>
    exact List.forall_mem_cons.mpr ⟨by decide,List.forall_mem_cons.mpr ⟨by decide,rest.line (by decide)⟩⟩
  | quoted _ q rest => exact List.forall_mem_cons.mpr ⟨q.not_lf, rest.line q⟩

theorem Lexeme.plain (h : Lexeme mode w) (split : c :: cs = w ++ tail)
    (ordinary : ¬(mode = true ∧ Quote c)) (unprefixed : ¬(c = 'b' ∧ cs.head? = some '"')) : Run Plain w := by
  cases h with
  | binary _ => obtain ⟨rfl,rfl⟩ := List.cons.inj split; exact (unprefixed ⟨rfl,rfl⟩).elim
  | name n => exact n.plain
  | number n => exact n.plain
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
    | binary _ => contradiction
    | number n => exact ((quote_other quote).2 n.first).elim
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
private theorem compete {f : Spelling} (head : ∀ cs rest, xs = cs ++ rest → Lexeme mode (c :: cs) → f (c :: cs))
    (eq : c :: xs = w ++ tail) (valid : Lexeme mode w) : f w := by
  cases w with
  | nil => exact (Lexeme.not_nil valid).elim
  | cons x rest =>
    cases (List.cons.inj eq).1
    exact head _ _ (List.cons.inj eq).2 valid

private theorem Tested.promote (tested : Tested f (c :: cs) result)
    (wrap : ∀ {w}, f w → Lexeme mode w) (head : ∀ ds rest, cs = ds ++ rest → Lexeme mode (c :: ds) → f (c :: ds)) :
    Tested (Lexeme mode) (c :: cs) result := by
  rcases tested with ⟨w, rest, best, span⟩ | ⟨empty, miss⟩
  · exact .inl ⟨w, rest, ⟨best.split, wrap best.valid,
      fun _ _ eq h => best.longest _ _ eq (compete head eq h)⟩, span⟩
  · exact .inr ⟨empty, fun _ _ eq h => miss _ _ eq (compete head eq h)⟩

/-- Characterize a complete word read outside quotes and comments.
    The result uses the longest viable lexical spelling across all classes.
    The empty sentinel indicates that no candidate exists. -/
theorem word_longest (h : Suffix s pos (c :: cs)) (ordinary : ¬(mode = true ∧ Quote c))
    (unprefixed : ¬(c = 'b' ∧ cs.head? = some '"')) :
    Tested (Lexeme mode) (c :: cs) (word s mode pos (s.getUtf8Byte pos h.inside)) := by
  by_cases name : Lexical.Initial c
  · apply Tested.promote (.inl (name_longest h name)) Lexeme.name
    intro ds rest eq t
    apply t.as_name name
    cases ds with
    | nil => simp
    | cons _ _ => simpa [eq] using unprefixed
  by_cases digit : Digit false c
  · apply Tested.promote (.inl (numeric_longest h digit)) Lexeme.number
    exact fun _ _ _ t => t.as_number digit
  apply Tested.promote (punctuation_longest h name digit) Lexeme.punctuation
  intro tail rest eq t
  cases t with
  | binary _ => exact (name (by decide)).elim
  | name n => exact (name n.1).elim
  | number n => exact (digit n.first).elim
  | punctuation n => exact n
  | quoted m q _ => exact (ordinary ⟨m,q⟩).elim

theorem Lexeme.binary_tail (h : Lexeme mode ('b' :: '"' :: cs)) : ThroughQuote '"' cs := by
  cases h with
  | binary b => exact b
  | quoted _ q _ => contradiction
  | name n =>
    have no : ¬Lexical.Subsequent '"' false := by unfold Lexical.Subsequent Lexical.Initial; decide
    exact (no (n.2 '"' (List.mem_cons_self ..))).elim
  | number n => have := n.first; contradiction
  | punctuation n => exact ((marks_other n).1 (by decide)).elim

theorem Lexeme.binary_longest (h : ThroughQuote '"' cs) (rest : List Char) :
    Longest (Lexeme mode) (('b' :: '"' :: cs) ++ rest) ('b' :: '"' :: cs) rest :=
  (h.longest (by decide) rest).prependTwo (.binary h) (fun _ b => b.binary_tail)

end ViveProofs.Grammar.Lexer
