-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor
import ViveProofs.Grammar.Lexer.Locations
import ViveProofs.Grammar.Lexical
import ViveProofs.Text.Prefix

/-! The fast decimal marker on a token selects the FLOAT spelling
    class in a scanned input. Decimal integers contain only digits
    and separators. Prefixed integers retain 0x or 0b. -/
namespace ViveProofs.Parser
open Vive.Surface
open Grammar.Lexer
open Grammar.Lexical (Floating)

def DecimalSpelling (t : Token) := Floating t.text
def Decimals (ts : Array Token) := ∀ t ∈ ts.toList, t.isDecimal → DecimalSpelling t

private theorem not_contains (w : String) (k : Char) : w.contains k = false ↔ ∀ c ∈ w.toList, c ≠ k := by
  have all := (Text.Suffix.start w).all (i := 0) (fun c => !(c == k))
  simpa [String.contains,String.any] using all

private theorem digit_absent (h : Digits none cs) {c : Char} (bad : ¬Digit none c) (neq : c ≠ '_') :
    (String.mk cs).contains c = false := by
  apply (not_contains _ _).mpr
  rintro _ mem rfl
  exact (Grammar.Lexical.decimal_chars h _ mem).elim bad neq

private def marked (w : String) := ({(default : Token) with text := w}).isDecimal

theorem marker_not_base10 (p : Lexer.RadixPrefix) (cs : List Char) :
    (number.prefix? (String.mk ('0' :: marker p :: cs))).isNone = false := by
  cases p with
  | hex =>
    have pref : (String.mk ('0' :: 'x' :: cs)).startsWith "0x" := (Text.startsWith_iff _ _).mpr ⟨_,rfl⟩
    simp [numeralPrefix_eq,marker,pref]
  | binary =>
    have pref : (String.mk ('0' :: 'b' :: cs)).startsWith "0b" := (Text.startsWith_iff _ _).mpr ⟨_,rfl⟩
    simp only [numeralPrefix_eq,marker,pref,↓reduceIte]
    split <;> rfl

private theorem not_marked (h : Numeral cs) : marked (String.mk cs) = false := by
  cases h with
  | prefixed p _ => simp [marked,Token.isDecimal,Token.isBase10,marker_not_base10 p]
  | decimal d =>
    have a := digit_absent d (c := '.') (by decide) (by decide)
    have b := digit_absent d (c := 'e') (by decide) (by decide)
    have c := digit_absent d (c := 'E') (by decide) (by decide)
    simp [marked,Token.isDecimal,Token.isBase10,a,b,c]

private theorem contains_of_mem {w : String} (h : c ∈ w.toList) : w.contains c = true := by
  by_cases bad : w.contains c = true
  · exact bad
  have no : w.contains c = false := Bool.eq_false_iff.mpr bad
  exact ((not_contains w c).mp no c h rfl).elim

private theorem marked_float (h : Floating w) : marked w := by
  have digit : w.front.isDigit := by
    obtain ⟨c,cs,eq,d⟩ := h.initial
    have same : w = String.mk (c :: cs) := by rw [←eq]; rfl
    rw [same]
    change c.isDigit = true
    simpa [Digit,Char.isDigit] using d
  have no (c : Char) (forbidden : ¬Grammar.Lexical.FloatChar c) :
      w.startsWith (String.mk ['0',c]) = false := by
    apply Bool.eq_false_iff.mpr
    intro prefix_
    obtain ⟨tail,eq⟩ := (Text.startsWith_iff _ _).mp prefix_
    have x : c ∈ w.toList := by rw [eq]; exact List.Mem.tail _ (.head _)
    exact forbidden (h.alphabet _ x)
  have noHex : w.startsWith "0x" = false := no 'x' (by unfold Grammar.Lexical.FloatChar; decide)
  have noBinary : w.startsWith "0b" = false := no 'b' (by unfold Grammar.Lexical.FloatChar; decide)
  obtain ⟨_,mem,rfl | rfl | rfl⟩ := h.mark <;>
    simp [marked,Token.isDecimal,Token.isBase10,numeralPrefix_eq,digit,noHex,noBinary,contains_of_mem mem]

/-- Every EBNF float has the mark used by the production parser. -/
theorem DecimalSpelling.marker (h : DecimalSpelling t) : t.isDecimal := marked_float h

private theorem from_lexeme (h : Lexeme cs) (mark : marked (String.mk cs)) : Floating (String.mk cs) := by
  cases cs with
  | nil => exact (Lexeme.not_nil h).elim
  | cons c cs =>
    have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mark).1).1
    change c.isDigit = true at first
    have d : Digit none c := by simpa [Char.isDigit,Digit] using first
    cases h.as_number d with
    | float spelling => exact spelling
    | integer n =>
      rw [not_marked n] at mark
      contradiction

private theorem from_token (h : tok.text = "<eof>" ∨ Lexeme tok.text.toList)
    (mark : tok.isDecimal) : DecimalSpelling tok := by
  change marked tok.text = true at mark
  rcases h with end_ | spelling
  · rw [end_] at mark
    cases mark
  · exact from_lexeme spelling mark

theorem lex_decimals (input : lex path text line = .ok ts) : Decimals ts :=
  fun _ h => from_token (lex_member input h)

theorem Decimals.at (numbers : Decimals s.tokens) : (token s).isDecimal → DecimalSpelling (token s) := by
  unfold token
  cases hit : s.tokens[s.pos+0]? with
  | some t => exact numbers _ (Array.mem_toList.mpr (Array.mem_of_getElem? hit))
  | none =>
    rw [Array.back!_eq_back?]
    cases last : s.tokens.back? with
    | none => intro h; cases h
    | some t => exact numbers _ (Array.mem_toList.mpr (Array.mem_of_getElem? last))

/-- At any cursor in a lexed array the marker and FLOAT spelling are
    equivalent, including the read of the buffer's final token. -/
theorem Decimals.iff (numbers : Decimals s.tokens) : (token s).isDecimal ↔ DecimalSpelling (token s) :=
  ⟨numbers.at,DecimalSpelling.marker⟩

end ViveProofs.Parser
