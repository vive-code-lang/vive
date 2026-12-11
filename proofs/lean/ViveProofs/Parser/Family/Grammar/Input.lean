-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Private
import ViveProofs.Parser.Family.Bindings
import ViveProofs.Parser.Application.Trail
import ViveProofs.Parser.Syntax
import ViveProofs.Parser.Priority
import ViveProofs.Text.Pattern

/-! A prebound code symbol can occur in a substituted token, while
    an authored group and member are separate tokens. Every authored
    literal belongs to its corresponding numeric or byte class. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Grammar
open Grammar.Lexer (Lexeme)
open Grammar.Lexical (vocabulary)
open Frame (Codes)
open Vive.Core.ByteLiterals (decode)

namespace Form

private theorem generated {word : String} (h : (Codes.qualified? word).isSome) :
    ∃ c cs, word.toList = c::cs ∧ Lexical.Initial c ∧ ':' ∈ word.toList := by
  unfold Codes.qualified? at h
  by_cases colon : word.contains ':'
  · simp [guard,colon] at h
    split at h
    next group member fields =>
      have eq := Text.Pattern.two fields
      have valid : Vive.Identifier.valid group := by
        by_cases hit : Vive.Identifier.valid group
        · exact hit
        · simp [guard,hit] at h; contradiction
      have name := (Lexical.name_iff _).mp valid
      rcases group with ⟨_ | ⟨c,cs⟩⟩
      · contradiction
      · subst word
        refine ⟨c,cs ++ [':',':'] ++ member.toList,rfl,name.1,?_⟩
        change ':' ∈ (c :: cs) ++ [':',':'] ++ member.toList
        simp
    next => contradiction
  · simp [guard,colon] at h; contradiction

theorem unbound {word : String} (atom : word = "<eof>" ∨ Lexeme mode word.toList) :
    Codes.qualified? word = none := by
  cases read : Codes.qualified? word with
  | none => rfl
  | some v =>
    obtain ⟨c,cs,eq,first,sep⟩ := generated (word:=word) (by simp [read])
    rcases atom with rfl | atom
    · exact False.elim ((by decide : ':' ∉ "<eof>".toList) sep)
    · rw [eq] at atom
      have n : Lexical.Name (String.mk (c::cs)) := atom.as_name first
      have miss : ¬Lexical.Subsequent ':' false := by unfold Lexical.Subsequent Lexical.Initial; decide
      rw [eq] at sep
      exact False.elim (n.excludes miss sep)

/-- The scanner leaves a subscript separate from an authored identifier. -/
private theorem notIndexed {word : String} (atom : word = "<eof>" ∨ Lexeme mode word.toList) :
    ¬Frame.Family.indexedCell word := by
  intro hit
  simp only [Frame.Family.indexedCell,Bool.and_eq_true,Bool.or_eq_true] at hit
  have first := hit.1.resolve_right (private_inaccessible atom)
  have mark := (Text.contains_iff word '[').mp hit.2
  rcases atom with rfl | atom
  · exact (by decide : '[' ∉ "<eof>".toList) mark
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  have start : Text.Suffix (String.mk (c::cs)) 0 (c::cs) := Text.Suffix.start _
  rw [start.byte,Grammar.Lexer.lead_letter] at first
  have n : Lexical.Name (String.mk (c::cs)) := atom.as_name first
  exact n.excludes (by unfold Lexical.Subsequent Lexical.Initial; decide) mark

open Grammar.Lexer in
private theorem openingBracket (h : Lexeme mode ('[' :: tail)) : tail = [] := by
  cases h with
  | name n => exact ((by unfold Grammar.Lexical.Initial; decide : ¬Grammar.Lexical.Initial '[') n.1).elim
  | number n => exact ((by decide : ¬Digit false '[') n.first).elim
  | quoted _ q _ => exact ((by decide : ¬Quote '[') q).elim
  | punctuation p =>
    cases p with
    | one => rfl
    | two hit => exact ((by decide +kernel : ∀ pair ∈ doubles, pair.1 ≠ '[') _ hit rfl).elim
    | three hit => exact ((by decide : ¬shift '[') hit).elim

private theorem notList {word : String} (atom : word = "<eof>" ∨ Lexeme mode word.toList) :
    ¬(word.front = '[' ∧ word.back = ']') := by
  rintro ⟨left,right⟩
  rcases atom with rfl | atom
  · contradiction
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  change c = '[' at left
  subst c
  obtain rfl := openingBracket atom
  contradiction

structure Atom (t : Token) : Prop where
  separate : ¬Frame.Family.indexedCell t.text
  name : Frame.Family.indexSymbol t.text → Vive.Identifier.valid t.text
  bytes : (decode t.text).isOk → vocabulary.token "BYTE-STRING" t
  number : NumericOrBound t.text → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t

structure Input (s : Cursor) : Prop where
  ranked : Ranked s.tokens
  plain : PlainNames s
  at_ : ∀ {t : Cursor}, t.tokens = s.tokens → Atom (token t)

theorem Input.span (h : Input s) (move : Span s t) : Input t :=
  ⟨move.tokens.symm ▸ h.ranked,h.plain.span move,fun eq => h.at_ (eq.trans move.tokens)⟩

theorem Input.advance (h : Input s) : Input (advance s) := h.span .advance

theorem input (h : Scanned path row lineNum ts) : Input {path,tokens:=ts} := by
  have got := Grammar.Lexer.lexMixed_located (scanned_iff.mpr h)
  refine ⟨lexMixed_ranked (scanned_iff.mpr h),?_,?_⟩
  · intro n named
    simpa [Named,Cursor.hasPlace] using named
  intro s eq
  have same : s.tokens = ts := eq
  have terminal := h.terminal
  have mem : token s ∈ ts.toList := by rw [←same]; exact Terminal.member (same.symm ▸ terminal)
  have atom := got.member mem
  refine ⟨notIndexed atom,?_,?_,?_⟩
  · simp [Frame.Family.indexSymbol,Frame.placeName,private_inaccessible atom,unbound atom]
  · intro ok
    have lf : Grammar.Lexer.SingleLine (token s).text.toList := by
      rcases atom with eof | real
      · rw [eof]
        change ∀ c ∈ ['<','e','o','f','>'], c ≠ '\n'
        simp
      · exact real.line
    cases r : decode (token s).text with
    | error e => rw [r] at ok; contradiction
    | ok bs => exact (Lexical.byte_string_iff _).mpr ⟨_,lf,Grammar.ByteLiterals.decode_iff.mp r⟩
  · intro num
    rcases num with (digit | codepoint) | list_
    · exact Applications.Numbers.located got _ mem digit
    · rw [unbound atom] at codepoint; contradiction
    · exact (notList atom list_).elim

end Form

end ViveProofs.Parser.Family
