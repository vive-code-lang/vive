-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Private
import ViveProofs.Grammar.Lexer.Classes
import ViveProofs.Parser.Family.Bindings
import ViveProofs.Parser.Application.Trail
import ViveProofs.Parser.Path.Syntax
import ViveProofs.Text.Scan

/-! A prebound code symbol can occur in a substituted token, while
    an authored group and member are separate tokens. Every authored
    literal belongs to its corresponding numeric or byte class. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Grammar
open Grammar.Lexer (Lexeme)
open Grammar.Lexical (vocabulary)
open Vive.Core.ByteLiterals (decode)

namespace Form

open ViveProofs.Text ViveProofs.Grammar.Lexer Vive.Surface.Lexer in
private theorem whole_quote (tail : List Char) (atom : Lexeme ('`' :: tail)) :
    ¬Frame.Family.followsQuote (String.mk ('`' :: tail)) := by
  let s := String.mk ('`' :: tail)
  have mark : Quote '`' := by decide
  have body := (Lexeme.quote_tail mark).mp atom
  have begin_ : Text.Suffix s 0 ('`' :: tail) := Text.Suffix.start s
  have start := begin_.forward mark.ascii
  have spec := quoteEnd_spec mark (Offset.first 0) start 1 1 false
  change ¬Frame.Family.followsQuote s
  unfold Frame.Family.followsQuote
  cases hit : quoteEnd s (ascii '`') (Offset.first 0) 1 false with
  | none => simp
  | some out =>
    rw [hit] at spec
    obtain ⟨tokens,rest,maximal,offset⟩ := spec
    obtain ⟨rfl,_⟩ := maximal.unique (by simpa using body.longest mark [])
    have eq := congrArg Prod.fst offset
    change out.1.val = 1 + width tokens at eq
    simp [eq,s]
    change width ('`' :: tokens) ≤ _
    simp [mark.ascii.size]

/-- The scanner leaves field, member and index delimiters separate from
    an authored identifier. Only a bound cell can already contain them. -/
private theorem notPath {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList) :
    ¬Frame.Family.pathCell word true := by
  intro hit
  simp only [Frame.Family.pathCell,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at hit
  obtain ⟨hit,unquoted⟩ := hit
  have single : ¬ ((word.front == '`') = true ∧ Frame.Family.followsQuote word) := by
    rintro ⟨front,more⟩
    rcases atom with rfl | atom
    · contradiction
    rcases word with ⟨_ | ⟨c,cs⟩⟩
    · contradiction
    have eq : c = '`' := beq_iff_eq.mp front
    subst c
    exact whole_quote cs atom more
  have first := (hit.1.resolve_right single).resolve_right (private_inaccessible atom)
  rcases atom with rfl | atom
  · contradiction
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
  apply hit.2
  apply start.scan_all.mpr
  intro x mem
  have excludes (mark : Char) (no : ¬Lexical.Subsequent mark false) : x ≠ mark :=
    fun eq => n.excludes no (eq ▸ mem)
  simp only [Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨excludes _ ?_,excludes _ ?_⟩,excludes _ ?_⟩ <;>
    unfold Lexical.Subsequent Lexical.Initial <;> decide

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

private theorem physical {word : String} (atom : word = "<eof>" ∨ Lexeme word.toList)
    (name : Frame.placeWord word) : Lexical.PhysicalName word := by
  simp [Frame.placeWord,Frame.placeName,private_inaccessible atom] at name
  rcases name with id | quote
  · exact .inl (Grammar.Lexer.name_hyphen ((Grammar.Lexical.name_iff _).mp id))
  rcases atom with rfl | lit
  · contradiction
  rcases word with ⟨_ | ⟨c,cs⟩⟩
  · contradiction
  change c = '`' at quote
  subst c
  exact .inr ⟨cs,rfl,(Lexeme.quote_tail (by decide)).mp lit⟩

structure Atom (t : Token) : Prop where
  separate : ¬Frame.Family.pathCell t.text true
  name : Frame.Family.placeCell t.text → vocabulary.token "CORE-NAME" t
  bytes : (decode t.text).isOk → vocabulary.token "BYTE-STRING" t
  number : NumberOrGroup t.text → vocabulary.token "INT" t ∨ vocabulary.token "FLOAT" t

structure Input (s : Cursor) : Prop where
  at_ : ∀ {t : Cursor}, t.tokens = s.tokens → Atom (token t)

theorem Input.span (h : Input s) (move : Span s t) : Input t :=
  ⟨fun eq => h.at_ (eq.trans move.tokens)⟩

theorem Input.advance (h : Input s) : Input (advance s) := h.span .advance

theorem Input.labels (input : Input s) : LabelStream s.tokens := by
  intro t eq id
  by_cases name : Frame.placeWord (token t).text
  · exact (input.at_ eq).name (by simp [Frame.Family.placeCell,name])
  have plain : ¬Vive.Identifier.privateName (token t).text ∧ (token t).text.front ≠ '`' := by
    simp [Frame.placeWord,Frame.placeName,Frame.privateName] at name
    exact ⟨Bool.eq_false_iff.mp name.1.2,name.2⟩
  apply (Lexical.core_name_iff _).mpr
  left
  simpa [CatalogLabel,operandName_self _ plain.1,Token.unquoted,plain.2] using id

theorem input (h : Scanned path row lineNum ts) : Input {path,tokens:=ts} := by
  have got := Grammar.Lexer.lex_located (scanned_iff.mpr h)
  refine ⟨?_⟩
  intro s eq
  have same : s.tokens = ts := eq
  have terminal := h.terminal
  have mem : token s ∈ ts.toList := by rw [←same]; exact Terminal.member (same.symm ▸ terminal)
  have atom := got.member mem
  refine ⟨notPath atom,?_,?_,?_⟩
  · intro key
    apply (Lexical.core_name_iff _).mpr
    apply physical atom
    simpa [Frame.Family.placeCell,notPath atom] using key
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
    rcases num with digit | group
    · exact Applications.Numbers.located got _ mem digit
    · exact (notGroup atom group).elim

end Form

end ViveProofs.Parser.Family
