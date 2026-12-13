-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Private
import ViveProofs.Parser.Family.Bindings
import ViveProofs.Parser.Application.Trail
import ViveProofs.Parser.Syntax
import ViveProofs.Text.Pattern
import ViveProofs.Text.Scan
import ViveProofs.Codes.Qualified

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
    ∃ c cs, word.toList = c::cs ∧ Lexical.Initial c ∧ cs.head? ≠ some '"' ∧ ':' ∈ word.toList := by
  have hit : (Codes.parts? word).isSome := by
    cases e : Codes.parts? word
    · simp [Codes.qualified?,e] at h
    · simp
  unfold Codes.parts? at hit
  by_cases colon : word.contains ':'
  · simp [guard,colon] at hit
    split at hit
    next group member fields =>
      have eq := Text.Pattern.two fields
      have valid : Codes.familyName group := by
        by_cases e : Codes.familyName group
        · exact e
        · simp [guard,e] at hit; contradiction
      have name := (ViveProofs.Codes.familyName_iff _).mp valid
      obtain ⟨c,cs,start,initial⟩ := name.first
      have chars : group.data = c::cs := start
      refine ⟨c,cs ++ [':',':'] ++ member.toList,by simp [eq,chars],initial,?_,(Text.contains_iff ..).mp colon⟩
      have raw := name.unquoted
      rw [start] at raw
      cases cs with
      | nil => simp
      | cons d ds =>
        intro bad
        cases Option.some.inj bad
        simp at raw
    next => contradiction
  · simp [guard,colon] at hit; contradiction

theorem unbound {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList) :
    Codes.qualified? word = none := by
  cases read : Codes.qualified? word with
  | none => rfl
  | some v =>
    obtain ⟨c,cs,eq,first,head,sep⟩ := generated (word:=word) (by simp [read])
    rcases atom with rfl | atom
    · exact False.elim ((by decide : ':' ∉ "<eof>".toList) sep)
    · rw [eq] at atom
      have n : Lexical.Name (String.mk (c::cs)) := atom.as_name first (fun h => head h.2)
      have miss : ¬Lexical.Subsequent ':' false := by unfold Lexical.Subsequent Lexical.Initial; decide
      rw [eq] at sep
      exact False.elim (n.excludes miss sep)

/-- The scanner leaves both field and index delimiters separate from
    an authored identifier. Only a bound cell can already contain them. -/
private theorem notPath {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList) :
    ¬Frame.Family.pathCell word := by
  intro hit
  simp only [Frame.Family.pathCell,Text.scan_either,Bool.and_eq_true,Bool.or_eq_true] at hit
  obtain ⟨hit,unquoted⟩ := hit
  have first := hit.1.resolve_right (private_inaccessible atom)
  obtain ⟨mark,separator,present⟩ : ∃ mark, (mark = '[' ∨ mark = '.') ∧ mark ∈ word.toList := by
    rcases hit.2 with index | field
    · exact ⟨'[',.inl rfl,(Text.contains_iff ..).mp index⟩
    · exact ⟨'.',.inr rfl,(Text.contains_iff ..).mp field⟩
  rcases atom with rfl | atom
  · have no : mark ∉ "<eof>".toList := by rcases separator with rfl | rfl <;> decide
    exact no present
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  have start : Text.Suffix (String.mk (c::cs)) 0 (c::cs) := Text.Suffix.start _
  rw [start.byte,Grammar.Lexer.lead_letter] at first
  have n : Lexical.Name (String.mk (c::cs)) := atom.as_name first (by
    rintro ⟨rfl,head⟩
    cases cs with
    | nil => contradiction
    | cons d ds =>
      cases Option.some.inj head
      have binary := Grammar.ByteLiterals.binary_iff.mpr (show ∃ tail, (String.mk ('b'::'"'::ds)).toList = 'b'::'"'::tail from ⟨ds,rfl⟩)
      simp [binary] at unquoted)
  have other : ¬Lexical.Subsequent mark false := by
    rcases separator with rfl | rfl <;> unfold Lexical.Subsequent Lexical.Initial <;> decide
  exact n.excludes other present

open Grammar.Lexer in
private theorem openingMark (h : Lexeme (c :: tail)) (mark : c = '[' ∨ c = '(') : tail = [] := by
  cases h with
  | name n =>
    have no : ¬Grammar.Lexical.Initial c := by rcases mark with rfl | rfl <;> unfold Grammar.Lexical.Initial <;> decide
    exact (no n.1).elim
  | number n =>
    have no : ¬Digit none c := by rcases mark with rfl | rfl <;> decide
    exact (no n.first).elim
  | binary _ => simp at mark
  | quoted q _ =>
    have no : ¬Quote c := by rcases mark with rfl | rfl <;> decide
    exact (no q).elim
  | punctuation p =>
    cases p with
    | one => rfl
    | two hit =>
      have no : ∀ pair ∈ doubles, ¬(pair.1 = '[' ∨ pair.1 = '(') := by decide +kernel
      exact (no _ hit mark).elim
    | three hit => rcases hit with rfl | rfl <;> simp at mark
    | inclusive => simp at mark

private theorem notGroup {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList) :
    ¬((word.front = '[' ∧ word.back = ']') ∨ (word.front = '(' ∧ word.back = ')')) := by
  intro group
  have mark : word.front = '[' ∨ word.front = '(' := group.imp And.left And.left
  rcases atom with rfl | atom
  · rcases mark with h | h <;> contradiction
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · rcases mark with h | h <;> contradiction
  change c = '[' ∨ c = '(' at mark
  obtain rfl := openingMark atom mark
  rcases mark with rfl | rfl <;> rcases group with ⟨_,bad⟩ | ⟨_,bad⟩ <;> contradiction

open Grammar.Lexer in
private theorem escapedName (h : Lexeme ('`' :: tail)) : ThroughQuote '`' tail := by
  cases h with
  | name n => exact ((by unfold Lexical.Initial; decide : ¬Lexical.Initial '`') n.1).elim
  | number n => exact ((by decide : ¬Digit none '`') n.first).elim
  | punctuation p => exact ((by decide +kernel : '`' ∉ singles) p.begins).elim
  | quoted _ body => exact body

private theorem placeWord (atom : t.text = "<eof>" ∨ Lexeme t.text.toList) (root : Frame.placeWord t.text) :
    vocabulary.token "CORE-NAME" t := by
  rw [Lexical.core_name_iff]
  simp [Frame.placeWord, Frame.placeName, private_inaccessible atom] at root
  rcases root with name | quoted
  · exact .inl (Grammar.Lexer.name_hyphen ((Lexical.name_iff _).mp name))
  rcases atom with eof | lex
  · rw [eof] at quoted
    contradiction
  cases e : t.text with
  | mk data =>
    cases data with
    | nil => rw [e] at quoted; contradiction
    | cons c cs =>
      have mark : c = '`' := by simpa [e, String.front] using quoted
      subst c
      rw [e] at lex
      exact .inr ⟨cs,rfl,escapedName lex⟩

structure Atom (t : Token) : Prop where
  root : Frame.placeWord t.text → vocabulary.token "CORE-NAME" t
  separate : ¬Frame.Family.pathCell t.text
  name : Frame.Family.indexSymbol t.text → Vive.Identifier.valid t.text
  bytes : (decode t.text).isOk → vocabulary.token "BYTE-STRING" t
  number : NumericOrBound t.text → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t

structure Input (s : Cursor) : Prop where
  at_ : ∀ {t : Cursor}, t.tokens = s.tokens → Atom (token t)

theorem Input.span (h : Input s) (move : Span s t) : Input t :=
  ⟨fun eq => h.at_ (eq.trans move.tokens)⟩

theorem Input.advance (h : Input s) : Input (advance s) := h.span .advance

theorem input (h : Scanned path row lineNum ts) : Input {path,tokens:=ts} := by
  have got := Grammar.Lexer.lex_located (scanned_iff.mpr h)
  refine ⟨?_⟩
  intro s eq
  have same : s.tokens = ts := eq
  have terminal := h.terminal
  have mem : token s ∈ ts.toList := by rw [←same]; exact Terminal.member (same.symm ▸ terminal)
  have atom := got.member mem
  refine ⟨placeWord atom,notPath atom,?_,?_,?_⟩
  · simp [Frame.Family.indexSymbol,Frame.Family.rootName,Frame.placeName,private_inaccessible atom,unbound atom]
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
    rcases num with (digit | codepoint) | group
    · exact Applications.Numbers.located got _ mem digit
    · rw [unbound atom] at codepoint; contradiction
    · exact (notGroup atom group).elim

end Form

end ViveProofs.Parser.Family
