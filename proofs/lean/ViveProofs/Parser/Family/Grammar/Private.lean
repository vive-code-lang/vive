-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
import ViveProofs.Grammar.Lexer.Lexeme
import ViveProofs.Text.Prefix

/-! No lexical token, including a quoted symbol, can supply a private key. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Grammar.Lexer

theorem privateName_iff (word : String) : Frame.privateName word ↔ word.startsWith Vive.Identifier.privatePrefix := by
  simp only [Frame.privateName,Vive.Identifier.privateName,Bool.and_eq_true,Text.extractPrefix_iff]
  rw [beq_iff_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨tail,mark⟩ := (Text.startsWith_iff ..).mp h
  have first := Text.Suffix.start word
  rw [mark] at first
  exact first.char

private theorem outside (h : Lexeme ('#' :: tail)) : False := by
  cases h with
  | name n => exact (by unfold Grammar.Lexical.Initial; decide : ¬Grammar.Lexical.Initial '#') n.1
  | number n => exact (by decide : ¬Digit none '#') n.first
  | punctuation p => exact (by decide +kernel : '#' ∉ singles) p.begins
  | quoted q _ => exact (by decide : ¬Quote '#') q

def Unspellable (word : String) :=
  ¬Lexeme word.toList ∧ ¬ThroughQuote '`' (word.toList ++ ['`'])

theorem unspellable {word : String} (shape : word.toList = '#' :: '`' :: rest) : Unspellable word := by
  unfold Unspellable
  rw [shape]
  refine ⟨outside,?_⟩
  cases rest <;> intro h <;> cases h with
  | plain _ _ _ next =>
    cases next with | plain _ keep _ _ => exact keep rfl

theorem private_inaccessible {word : String} (h : word = "<eof>" ∨ Lexeme word.toList) :
    ¬Frame.privateName word := by
  intro valid
  rcases h with rfl | h
  · exact (by decide : ¬Frame.privateName "<eof>") valid
  have starts := (privateName_iff word).mp valid
  obtain ⟨_,prefix_⟩ := (Text.startsWith_iff ..).mp starts
  exact (unspellable prefix_).1 h

theorem private_unquoted {word : String} (h : ThroughQuote '`' (word.toList ++ ['`'])) :
    ¬Frame.privateName word := by
  intro valid
  have starts := (privateName_iff word).mp valid
  obtain ⟨rest,prefix_⟩ := (Text.startsWith_iff ..).mp starts
  exact (unspellable prefix_).2 h

end ViveProofs.Parser.Family
