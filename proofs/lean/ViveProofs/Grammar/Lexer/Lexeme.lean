-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Names
import ViveProofs.Grammar.Lexer.Decoding
import ViveProofs.Grammar.Lexer.Numbers
import ViveProofs.Grammar.Lexer.Quotes
import ViveProofs.Grammar.Lexer.Punctuation

/-! The lexical alternatives before keywords, escape decoding and parsing.
    The prefixes b" and be" select byte operands. Otherwise the first
    scalar distinguishes the class. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface.Lexer

/-- Number of letters before the quote, counting the initial b. -/
def prefixWidth (cs : List Char) : Nat :=
  if cs.head? = some '"' then 1
  else if cs.head? = some 'e' ∧ cs.tail.head? = some '"' then 2
  else 0

theorem prefixWidth_cases (h : prefixWidth cs ≠ 0) :
    (∃ xs, cs = '"' :: xs) ∨ (∃ xs, cs = 'e' :: '"' :: xs) := by
  unfold prefixWidth at h
  split at h
  · left; exact List.head?_eq_some_iff.mp (by assumption)
  split at h
  · rename_i hit
    obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp hit.1
    obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp (show xs.head? = some '"' from hit.2)
    exact .inr ⟨ys,rfl⟩
  · contradiction

theorem prefix_quote (hit : prefixWidth cs ≠ 0) : '"' ∈ cs := by
  rcases prefixWidth_cases hit with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp

inductive ByteBody : Spelling
  | raw (body : ThroughQuote '"' cs) : ByteBody ('"' :: cs)
  | packed (body : ThroughQuote '"' cs) : ByteBody ('e' :: '"' :: cs)

theorem ByteBody.mark (body : ByteBody cs) (rest) : prefixWidth (cs ++ rest) ≠ 0 := by
  cases body <;> simp [prefixWidth]

theorem ByteBody.raw_iff : ByteBody ('"' :: cs) ↔ ThroughQuote '"' cs :=
  ⟨fun h => by cases h; assumption, ByteBody.raw⟩

theorem ByteBody.packed_iff : ByteBody ('e' :: '"' :: cs) ↔ ThroughQuote '"' cs :=
  ⟨fun h => by cases h; assumption, ByteBody.packed⟩

inductive Lexeme : Spelling
  | name (h : Name xs) : Lexeme xs
  | number (h : Numeric xs) : Lexeme xs
  | punctuation (h : Punctuation xs) : Lexeme xs
  | binary (body : ByteBody cs) : Lexeme ('b' :: cs)
  | quoted (q : Quote c) (body : ThroughQuote c cs) : Lexeme (c :: cs)

local instance (c : Char) : Decidable (Lexical.Initial c) := by unfold Lexical.Initial; infer_instance

private theorem marks_other (h : Punctuation (c :: cs)) :
    ¬Lexical.Initial c ∧ ¬Digit none c ∧ ¬Quote c := by
  have base : ∀ c ∈ singles, ¬Lexical.Initial c ∧ ¬Digit none c ∧ ¬Quote c := by decide +kernel
  exact base _ h.begins

private theorem quote_other (q : Quote c) : ¬Lexical.Initial c ∧ ¬Digit none c := by
  rcases q with rfl | rfl <;> decide

private theorem name_not_digit (h : Lexical.Initial c) : ¬Digit none c := by
  intro digit
  have h := (lead_letter _).mpr h
  exact digit_not_letter digit h

theorem Lexeme.as_number (h : Lexeme (c :: cs)) (digit : Digit none c) : Numeric (c :: cs) := by
  cases h with
  | binary _ => contradiction
  | name n => exact (name_not_digit n.1 digit).elim
  | number n => exact n
  | punctuation n => exact ((marks_other n).2.1 digit).elim
  | quoted q _ => exact ((quote_other q).2 digit).elim

theorem Lexeme.as_name (h : Lexeme (c :: cs)) (name : Lexical.Initial c)
    (ordinary : ¬(c = 'b' ∧ prefixWidth cs ≠ 0)) : Name (c :: cs) := by
  cases h with
  | binary body => exact (ordinary ⟨rfl,by simpa using body.mark []⟩).elim
  | name n => exact n
  | number n => exact (name_not_digit name n.first).elim
  | punctuation n => exact ((marks_other n).1 name).elim
  | quoted q _ => exact ((quote_other q).1 name).elim

theorem Lexeme.not_nil : ¬Lexeme [] := by
  intro h
  cases h with
  | name n => contradiction
  | number n => exact Numeric.not_nil n
  | punctuation p => cases p

theorem Lexeme.line (h : Lexeme w) : SingleLine w := by
  cases h with
  | name n => exact fun _ m => (n.plain _ m).2
  | number n => exact fun _ m => (n.plain _ m).2
  | punctuation n => exact fun _ m => (n.plain _ m).2
  | binary body =>
    cases body with
    | raw rest | packed rest => simpa [SingleLine,Run] using rest.line (by decide)
  | quoted q rest => exact List.forall_mem_cons.mpr ⟨q.not_lf, rest.line q⟩

theorem Lexeme.plain (h : Lexeme w) (split : c :: cs = w ++ tail)
    (ordinary : ¬Quote c) (unprefixed : ¬(c = 'b' ∧ prefixWidth cs ≠ 0)) : Run Plain w := by
  cases h with
  | binary body =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj split
    exact (unprefixed ⟨rfl,body.mark _⟩).elim
  | name n => exact n.plain
  | number n => exact n.plain
  | punctuation n => exact n.plain
  | quoted q _ =>
    cases (List.cons.inj split).1
    exact (ordinary q).elim

theorem Lexeme.quote_tail (quote : Quote c) :
    Lexeme (c :: cs) ↔ ThroughQuote c cs := by
  constructor
  · intro h
    cases h with
    | name n => exact ((quote_other quote).1 n.1).elim
    | binary _ => contradiction
    | number n => exact ((quote_other quote).2 n.first).elim
    | punctuation n => exact ((marks_other n).2.2 quote).elim
    | quoted _ tail => exact tail
  · exact .quoted quote

/-- The spelling up to the closing quote is maximal even when the
    following source begins immediately with another token. -/
theorem Lexeme.quoted_longest (quote : Quote c) (body : ThroughQuote c cs) (rest : List Char) :
    Longest Lexeme ((c :: cs) ++ rest) (c :: cs) rest := by
  apply (body.longest quote rest).prepend (.quoted quote body)
  exact fun _ _ _ h => (Lexeme.quote_tail quote).mp h

/-- In a prefix that begins with the chosen character, every competing
    token spelling has that same first character. -/
private theorem compete {f : Spelling} (head : ∀ cs rest, xs = cs ++ rest → Lexeme (c :: cs) → f (c :: cs))
    (eq : c :: xs = w ++ tail) (valid : Lexeme w) : f w := by
  cases w with
  | nil => exact (Lexeme.not_nil valid).elim
  | cons x rest =>
    cases (List.cons.inj eq).1
    exact head _ _ (List.cons.inj eq).2 valid

private theorem Tested.promote (tested : Tested f (c :: cs) result)
    (wrap : ∀ {w}, f w → Lexeme w) (head : ∀ ds rest, cs = ds ++ rest → Lexeme (c :: ds) → f (c :: ds)) :
    Tested Lexeme (c :: cs) result := by
  rcases tested with ⟨w, rest, best, span⟩ | ⟨empty, miss⟩
  · exact .inl ⟨w, rest, ⟨best.split, wrap best.valid,
      fun _ _ eq h => best.longest _ _ eq (compete head eq h)⟩, span⟩
  · exact .inr ⟨empty, fun _ _ eq h => miss _ _ eq (compete head eq h)⟩

/-- Characterize a complete word read outside quotes and comments.
    The result uses the longest viable lexical spelling across all classes.
    The empty sentinel indicates that no candidate exists. -/
theorem word_longest (h : Suffix s pos (c :: cs)) (ordinary : ¬Quote c)
    (unprefixed : ¬(c = 'b' ∧ prefixWidth cs ≠ 0)) :
    Tested Lexeme (c :: cs) (word s pos (s.getUtf8Byte pos h.inside)) := by
  by_cases name : Lexical.Initial c
  · apply Tested.promote (.inl (name_longest h name)) Lexeme.name
    intro ds rest eq t
    apply t.as_name name
    rintro ⟨rfl,hit⟩
    rcases prefixWidth_cases hit with ⟨xs,rfl⟩ | ⟨xs,rfl⟩ <;> simp [eq,prefixWidth] at unprefixed
  by_cases digit : Digit none c
  · apply Tested.promote (.inl (numeric_longest h digit)) Lexeme.number
    exact fun _ _ _ t => t.as_number digit
  apply Tested.promote (punctuation_longest h name digit) Lexeme.punctuation
  intro tail rest eq t
  cases t with
  | binary _ => exact (name (by decide)).elim
  | name n => exact (name n.1).elim
  | number n => exact (digit n.first).elim
  | punctuation n => exact n
  | quoted q _ => exact (ordinary q).elim

theorem Lexeme.byte_tail (h : Lexeme ('b' :: cs)) (mark : prefixWidth cs ≠ 0) : ByteBody cs := by
  cases h with
  | binary b => exact b
  | quoted q _ => contradiction
  | name n =>
    have no : ¬Lexical.Subsequent '"' false := by unfold Lexical.Subsequent Lexical.Initial; decide
    exact (no (n.2 '"' (prefix_quote mark))).elim
  | number n => have := n.first; contradiction
  | punctuation n => exact ((marks_other n).1 (by decide)).elim

theorem Lexeme.binary_longest (body : ByteBody cs) (rest : List Char) :
    Longest Lexeme (('b' :: cs) ++ rest) ('b' :: cs) rest := by
  cases body with
  | raw h =>
    exact (h.longest (by decide) rest).prependTwo (.binary (.raw h))
      (fun _ b => ByteBody.raw_iff.mp (b.byte_tail (by simp [prefixWidth])))
  | packed h =>
    apply Longest.prepend (form := fun w => Lexeme ('b' :: w)) _ (.binary (.packed h)) (by intros; assumption)
    exact (h.longest (by decide) rest).prependTwo (.binary (.packed h))
      (fun _ b => ByteBody.packed_iff.mp (b.byte_tail (by simp [prefixWidth])))

end ViveProofs.Grammar.Lexer
