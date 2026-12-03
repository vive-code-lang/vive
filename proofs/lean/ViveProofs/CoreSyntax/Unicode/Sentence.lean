-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Unicode.Word
import ViveProofs.CoreSyntax.Spans

/-! A token grammar over Unicode scalars, independent of byte slicing.
    Every token emitted by the scanner has a complete scalar spelling
    and begins and ends at scalar boundaries in the original document. -/

namespace ViveProofs.CoreSyntax.Unicode
open ViveProofs.Text

inductive Sentence : List Char → List String → Prop where
  | eof : Sentence [] []
  | comment : Sentence ('#' :: rest) []
  | gap (space : Whitespace c) (rest : Sentence cs tail) : Sentence (c :: cs) tail
  | left (rest : Sentence cs tail) : Sentence ('(' :: cs) ("(" :: tail)
  | right (rest : Sentence cs tail) : Sentence (')' :: cs) (")" :: tail)
  | word (word : Word {} src (c :: cs) next) (rest : Sentence next tail) :
      Sentence src (String.mk (c :: cs) :: tail)

theorem Sentence.exists (source : List Char) : ∃ words, Sentence source words := by
  cases source with
  | nil => exact ⟨_,.eof⟩
  | cons c cs =>
    by_cases delim : Ends {} c
    · rcases delim.2 with rfl | ⟨_,other⟩
      · exact ⟨_,.comment⟩
      · obtain ⟨_,tail⟩ := Sentence.exists cs
        rcases other with space | rfl | rfl
        · exact ⟨_,.gap space tail⟩
        · exact ⟨_,.left tail⟩
        · exact ⟨_,.right tail⟩
    · obtain ⟨taken,next,word⟩ := Word.exists cs (advance {} c)
      have shorter : next.length < (c :: cs).length := by rw [word.split]; simp; omega
      obtain ⟨_,tail⟩ := Sentence.exists next
      exact ⟨_,.word (.char delim word) tail⟩
termination_by source.length

/-- The token is a contiguous sequence of whole Unicode scalars in the source.
    Its written spelling occupies precisely the reported byte span. -/
def Aligned (s : String) (t : Token) :=
  ∃ rest, Suffix s t.first ((t.text s).toList ++ rest) ∧ t.stop = t.first + (t.text s).utf8ByteSize

private def Receipt (s : String) (start stop : Nat) (words : List String) :=
  ∃ ts, Tokens s stop start ts ∧ ts.map (Token.text s) = words ∧ ∀ t ∈ ts, Aligned s t

private theorem Receipt.add (h : Receipt s next stop words)
    (head : Aligned s t) (text : t.text s = w)
    (emit : ∀ {ts}, Tokens s stop next ts → Tokens s stop i (t :: ts)) :
    Receipt s i stop (w :: words) := by
  obtain ⟨_,tail,body,aligned⟩ := h
  exact ⟨_,emit tail, by simp [text,body], List.forall_mem_cons.mpr ⟨head,aligned⟩⟩

private theorem Whitespace.size (h : Whitespace c) : c.utf8Size = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem Sentence.receipt (lex : Sentence src words) (h : Suffix s i (src ++ after)) :
    Receipt s i (i + width src) words := by
  induction lex generalizing i with
  | eof => exact ⟨[],.eof,rfl, by simp⟩
  | comment =>
    exact ⟨[],.comment (by rw [width_cons]; have := '#'.utf8Size_pos; omega)
      ((byte_is h '#' (by decide)).mpr rfl),rfl,by simp⟩
  | gap gap _ ih =>
    have next := ih h.tail
    rw [gap.size] at next
    obtain ⟨ts,tokens,rest⟩ := next
    rw [width_cons,gap.size,← Nat.add_assoc]
    exact ⟨ts, .gap (by omega) ((space_iff h).mpr gap) tokens, rest⟩
  | left _ ih =>
    rw [width_cons, show '('.utf8Size = 1 from rfl, ← Nat.add_assoc]
    exact (ih h.tail).add (t := .openParen i) ⟨_, h, rfl⟩ rfl
      (.openParen (by have := '('.utf8Size_pos; omega) ((byte_is h '(' (by decide)).mpr rfl))
  | right _ ih =>
    rw [width_cons, show ')'.utf8Size = 1 from rfl, ← Nat.add_assoc]
    exact (ih h.tail).add (t := .closeParen i) ⟨_, h, rfl⟩ rfl
      (.closeParen (by have := ')'.utf8Size_pos; omega) ((byte_is h ')' (by decide)).mpr rfl))
  | @word src c cs next tail w rest ih =>
    have offset : i + width (c :: cs) + width next = i + width src := by
      rw [w.split,width_append,Nat.add_assoc]
    have more := ih (w.resume h)
    rw [offset] at more
    have aligned : Aligned s (.word i (i + width (c :: cs))) := by
      refine ⟨next ++ after,?_,?_⟩
      · simp only [Token.first, Token.text, w.spelling h]
        rw [w.split,List.append_assoc] at h
        exact h
      · simp only [Token.first, Token.stop, Token.text, w.spelling h]
        rfl
    have pos := width_pos (xs := c :: cs) (by simp)
    exact more.add aligned (w.spelling h) (.word (w.atBoundary h) (by omega))

theorem aligned (h : Suffix s i (src ++ after)) (tokens : Tokens s (i + width src) i ts) :
    ∀ t ∈ ts, Aligned s t := by
  obtain ⟨_,lex⟩ := Sentence.exists src
  obtain ⟨us,read,_,all⟩ := lex.receipt h
  have valid : i + width src ≤ s.utf8ByteSize := by rw [h.size,width_append]; omega
  rwa [tokens.unique valid read]

theorem lineTokens_iff (h : Suffix s i (src ++ after)) :
    Vive.Source.lineTokens ⟨s,⟨i⟩,⟨i + width src⟩⟩ = words ↔ Sentence src words := by
  have valid : i + width src ≤ s.utf8ByteSize := by rw [h.size,width_append]; omega
  have complete {words} (lex : Sentence src words) :
      Vive.Source.lineTokens ⟨s,⟨i⟩,⟨i + width src⟩⟩ = words := by
    obtain ⟨ts,read,body,_⟩ := lex.receipt h
    exact (CoreSyntax.lineTokens_iff _ (Nat.le_add_right ..) valid).mpr ⟨ts,read,body⟩
  constructor
  · intro eq
    obtain ⟨_,lex⟩ := Sentence.exists src
    rw [← eq, complete lex]
    exact lex
  · exact complete

/-- For any string the lexical grammar determines its exact tokenizer result. -/
theorem tokens_iff (s : String) : Vive.Source.tokens s = words ↔ Sentence s.toList words := by
  have at_ : Suffix s 0 (s.toList ++ []) := by simpa using Suffix.start s
  have result := lineTokens_iff at_ (words := words)
  simp only [Nat.zero_add] at result
  exact result

end ViveProofs.CoreSyntax.Unicode
